-- Prove2me | solution 1 for IntConeFPT.gls_lex_oracle
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-11-27T13:11:50.698509+00:00
-- url     : https://prove2.me/submissions/b6d83406-6c22-4a91-a9dc-5a6fead6d321
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_79.hex_f4.Def_IntConeFPT_OracleMachine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Theorems.hex_75.hex_f8.Thm_IntConeFPT_oracle_loop
import Theorems.hex_df.hex_fb.Thm_IntConeFPT_gls_lex_controller

/-!
# GLS lexicographic column generation as an oracle algorithm: reduction

The statement is split into
* `IntConeFPT.oracle_loop`: a polynomial-time controller on bit strings that alternately asks
  an oracle query and receives the answer is realized by an oracle machine, and
* `IntConeFPT.gls_lex_controller`: the column generation algorithm as such a controller.
-/

namespace IntConeFPT.GlsReduction

lemma bound_arith (n C2 c R S : ℕ) (hn : 3 ≤ n) (hR : R ≤ n ^ C2) (hS : S ≤ n ^ C2) :
    (R + 1) * (S + 2) ^ c ≤ n ^ ((C2 + 1) * (c + 1)) := by
  have hpos : 1 ≤ n ^ C2 := Nat.one_le_pow _ _ (by omega)
  have h1 : R + 1 ≤ n ^ (C2 + 1) := by
    rw [pow_succ]
    nlinarith
  have h2 : S + 2 ≤ n ^ (C2 + 1) := by
    rw [pow_succ]
    nlinarith
  calc (R + 1) * (S + 2) ^ c ≤ n ^ (C2 + 1) * (n ^ (C2 + 1)) ^ c :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 c)
    _ = n ^ ((C2 + 1) * (c + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf

end IntConeFPT.GlsReduction

open OnlineCRS.Combine IntConeFPT in
theorem solution :
    ∀ K : ℕ, ∃ C : ℕ, ∃ OM : OracleMachine,
      ∀ (d k : ℕ) (ctx : List Sym) (T A : Set (Gen d k)) (c s : (Fin d → ℝ) → ℝ),
        A ⊆ T → ∀ O : List Sym → List Sym,
        (∀ (ε : ℚ), 0 ≤ ε → ∀ (ax : Fin d → ℚ) (au : Fin k → ℚ),
          ∃ (x : Fin d → ℤ) (u : Fin k → ℚ) (cq sq : ℚ),
            ratGen x u ∈ A ∧ (cq : ℝ) = c (fun i => (x i : ℝ)) ∧
            (sq : ℝ) = s (fun i => (x i : ℝ)) ∧
            (∀ g ∈ T, (cq : ℝ) + (ε : ℝ) * sq - pairing (ratPair ax au) (ratGen x u).toReal ≤
              c (fun i => (g.1 i : ℝ)) + (ε : ℝ) * s (fun i => (g.1 i : ℝ)) -
                pairing (ratPair ax au) g.toReal) ∧
            (encGen x u ++ encRat cq ++ encRat sq ++ [3]).length ≤ ctx.length ^ K ∧
            O (ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au) =
              encGen x u ++ encRat cq ++ encRat sq ++ [3]) →
        ∀ (z : Fin d → ℚ) (w : Fin k → ℚ) (n : ℚ),
          ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) = 0 ∨
            (0 < (n : ℝ) ∧ ((n : ℝ)⁻¹ • (ratPair z w).1, (n : ℝ)⁻¹ • (ratPair z w).2) ∈
              convexHull ℝ (Gen.toReal '' T)) →
          let inp := encNat d ++ [3] ++ encNat k ++ [3] ++ encVec z ++ encVec w ++ encRat n ++ [3] ++ ctx
          ∃ o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List ((Fin d → ℤ) × (Fin k → ℚ) × ℚ),
            (∀ θ : Gen d k →₀ ℝ, IsFracRep T θ ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) →
              (o.1 : ℝ) ≤ fracCost c θ) ∧
            (∀ g ∈ T, pairing (ratPair o.2.1.1 o.2.1.2) g.toReal + (o.2.2.1 : ℝ) ≤
              c (fun i => (g.1 i : ℝ))) ∧
            (o.1 : ℝ) = pairing (ratPair o.2.1.1 o.2.1.2) (ratPair z w) + (o.2.2.1 : ℝ) * n ∧
            o.2.2.2.length ≤ d + k + 1 ∧
            (o.2.2.2.map fun e => (e.1, e.2.1)).Nodup ∧
            (∀ e ∈ o.2.2.2, ratGen e.1 e.2.1 ∈ A ∧ 0 < e.2.2) ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ) • (ratGen e.1 e.2.1).toReal).sum = ratPair z w ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ)).sum = n ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ) * c (fun i => (e.1 i : ℝ))).sum = o.1 ∧
            (∀ θ : Gen d k →₀ ℝ, IsFracRep T θ ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) →
              fracCost c θ ≤ o.1 →
              (o.2.2.2.map fun e => (e.2.2 : ℝ) * s (fun i => (e.1 i : ℝ))).sum ≤ fracCost s θ) ∧
            (encOracle o).length ≤ inp.length ^ C ∧
            ORunsWithin OM O
              (fun q => q.length ≤ inp.length ^ C ∧ ∃ (ε : ℚ) (ax : Fin d → ℚ) (au : Fin k → ℚ),
                0 ≤ ε ∧ q = ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au)
              inp (encNat d ++ [3] ++ encNat k ++ [3] ++ encOracle o) (inp.length ^ C) := by
  intro K
  obtain ⟨C2, step, hstep, hctl⟩ := IntConeFPT.gls_lex_controller K
  obtain ⟨c, OM, hOM⟩ := IntConeFPT.oracle_loop step hstep
  refine ⟨(C2 + 1) * (c + 1), OM, ?_⟩
  intro d k ctx T A cf sf hAT O hO z w n hzw
  intro inp
  obtain ⟨o, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hlen, R, σ, q, st, hR, hσ0, hloop, hfin, hS⟩ :=
    hctl d k ctx T A cf sf hAT O hO z w n hzw
  have hn : 3 ≤ inp.length := by
    simp only [inp, List.length_append, List.length_cons, List.length_nil]; omega
  have hmono : inp.length ^ C2 ≤ inp.length ^ ((C2 + 1) * (c + 1)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  refine ⟨o, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, le_trans hlen hmono, ?_⟩
  have hrun := hOM O
    (fun q => q.length ≤ inp.length ^ ((C2 + 1) * (c + 1)) ∧ ∃ (ε : ℚ) (ax : Fin d → ℚ) (au : Fin k → ℚ),
      0 ≤ ε ∧ q = ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au)
    inp (encNat d ++ [3] ++ encNat k ++ [3] ++ encOracle o) R (inp.length ^ C2) σ q st hσ0
    (fun i hi => ⟨(hloop i hi).1, ⟨le_trans (hloop i hi).2.1 hmono, (hloop i hi).2.2.1⟩, (hloop i hi).2.2.2⟩)
    hfin hS
  obtain ⟨steps, hsteps, hhalt, hq⟩ := hrun
  exact ⟨steps, le_trans hsteps (IntConeFPT.GlsReduction.bound_arith _ C2 c R _ hn hR le_rfl), hhalt, hq⟩
