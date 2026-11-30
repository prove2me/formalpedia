-- Prove2me | solution 1 for IntConeFPT.gls_lex_controller
-- status  : ACCEPTED   (disprove)
-- author  : @ohnesorgefelix
-- created : 2026-11-28T14:04:11.406127+00:00
-- url     : https://prove2.me/submissions/37325ae8-4810-4ad3-ae84-29991ed6b483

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

open OnlineCRS.Combine

namespace IntConeFPT.CtrlDisproof

/-- Two bits per symbol. -/
abbrev bitsS (w : List Sym) : List Bool :=
  w.flatMap fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]
/-- The frame `0 x₁ 0 x₂ … 1 y`. -/
abbrev fr (x y : List Sym) : List Sym := x.flatMap (fun a => [(0 : Sym), a]) ++ 1 :: y

lemma pair_inj : ∀ s t : Sym, decide (2 ≤ s.1) = decide (2 ≤ t.1) →
    decide (s.1 % 2 = 1) = decide (t.1 % 2 = 1) → s = t := by decide

lemma bitsS_inj : ∀ a b : List Sym, bitsS a = bitsS b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [bitsS] at h
  | _ :: _, [], h => by simp [bitsS] at h
  | s :: a, t :: b, h => by
    simp only [bitsS, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [pair_inj s t h1 h2, bitsS_inj a b h3]

lemma fr_inj : ∀ (x x' y y' : List Sym), fr x y = fr x' y' → y = y'
  | [], [], y, y', h => by simpa [fr] using h
  | [], _ :: _, y, y', h => by simp [fr] at h
  | _ :: _, [], y, y', h => by simp [fr] at h
  | a :: x, b :: x', y, y', h => by
    simp only [fr, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact fr_inj x x' y y' h.2.2

lemma three_ne_fr (X x y : List Sym) : (3 : Sym) :: X ≠ fr x y := by
  cases x with
  | nil => simp [fr]
  | cons a x => simp [fr]

/-- A run of the controller against the constant oracle `W`, ending with the word `3 :: fin`. -/
def Run (step : List Bool → List Bool) (inp W fin : List Sym) : Prop :=
  ∃ (R : ℕ) (σ q st : ℕ → List Sym), σ 0 = 1 :: inp ∧
    (∀ i < R, step (bitsS (σ i)) = bitsS (fr (q i) (st i)) ∧ σ (i + 1) = fr (st i) W) ∧
    step (bitsS (σ R)) = bitsS (3 :: fin)

/-- The run is determined by the controller, the input and the oracle. -/
lemma run_unique (step : List Bool → List Bool) (inp W f1 f2 : List Sym)
    (h1 : Run step inp W f1) (h2 : Run step inp W f2) : f1 = f2 := by
  obtain ⟨R1, σ1, q1, st1, a0, ar, af⟩ := h1
  obtain ⟨R2, σ2, q2, st2, b0, br, bf⟩ := h2
  have key : ∀ i, i ≤ R1 → i ≤ R2 → σ1 i = σ2 i := by
    intro i
    induction i with
    | zero => intro _ _; rw [a0, b0]
    | succ i ih =>
      intro hi1 hi2
      have e := ih (by omega) (by omega)
      obtain ⟨s1, n1⟩ := ar i (by omega)
      obtain ⟨s2, n2⟩ := br i (by omega)
      rw [e, s2] at s1
      rw [n1, n2, fr_inj _ _ _ _ (bitsS_inj _ _ s1)]
  rcases lt_trichotomy R1 R2 with h | h | h
  · have e := key R1 le_rfl h.le
    obtain ⟨s2, _⟩ := br R1 h
    rw [e, s2] at af
    exact absurd (bitsS_inj _ _ af).symm (three_ne_fr _ _ _)
  · subst h
    have e := key R1 le_rfl le_rfl
    rw [e, bf] at af
    have := bitsS_inj _ _ af
    simpa using this.symm
  · have e := key R2 h.le le_rfl
    obtain ⟨s1, _⟩ := ar R2 h
    rw [← e, s1] at bf
    exact absurd (bitsS_inj _ _ bf).symm (three_ne_fr _ _ _)

lemma enc_one : encRat 1 = [0, 1, 2, 1] := by decide
lemma enc_third : encRat (1 / 3) = [0, 1, 2, 1, 1] := by
  have h1 : (1 / 3 : ℚ).num = 1 := by norm_num
  have h2 : (1 / 3 : ℚ).den = 3 := by norm_num
  rw [encRat, h1, h2]; decide
lemma enc_neg_two : encRat (-2) = [1, 0, 1, 2, 1] := by decide
lemma enc_amb : encRat 1 ++ encRat (-2) = encRat (1 / 3) ++ encRat 1 := by
  rw [enc_one, enc_third, enc_neg_two]; rfl

end IntConeFPT.CtrlDisproof

open OnlineCRS.Combine IntConeFPT IntConeFPT.CtrlDisproof in
theorem solution : ¬ (∀ K : ℕ, ∃ C : ℕ, ∃ step : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime step
        (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) ∧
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
            ∃ (R : ℕ) (σ q st : ℕ → List Sym),
              R ≤ inp.length ^ C ∧ σ 0 = 1 :: inp ∧
              (∀ i < R,
                step ((σ i).flatMap fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) =
                  (((q i).flatMap (fun a => [(0 : Sym), a]) ++ 1 :: st i).flatMap
                    fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) ∧
                (q i).length ≤ inp.length ^ C ∧
                (∃ (ε : ℚ) (ax : Fin d → ℚ) (au : Fin k → ℚ),
                  0 ≤ ε ∧ q i = ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au) ∧
                σ (i + 1) = (st i).flatMap (fun a => [(0 : Sym), a]) ++ 1 :: O (q i)) ∧
              step ((σ R).flatMap fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) =
                ((3 :: (encNat d ++ [3] ++ encNat k ++ [3] ++ encOracle o)).flatMap
                  fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) ∧
              ∀ i ≤ R, (σ i).length ≤ inp.length ^ C) := by
  intro h
  obtain ⟨C, step, -, H⟩ := h 1
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 1 → ℤ, x0 = fun _ => 5 := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u0 : Fin 0 → ℚ, u0 = fun _ => 0 := ⟨_, rfl⟩
  obtain ⟨ctx, hctx⟩ : ∃ ctx : List Sym, ctx = List.replicate 40 0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : List Sym, W = encGen x0 u0 ++ encRat 1 ++ encRat (-2) ++ [3] := ⟨_, rfl⟩
  have hW2 : W = encGen x0 u0 ++ encRat (1 / 3) ++ encRat 1 ++ [3] := by
    rw [hW, List.append_assoc (encGen x0 u0), enc_amb, ← List.append_assoc]
  have hlen : W.length ≤ ctx.length ^ 1 := by
    rw [hW, hctx, hx0, hu0]; decide
  obtain ⟨inp, hinp⟩ : ∃ inp : List Sym, inp = encNat 1 ++ [3] ++ encNat 0 ++ [3] ++
      encVec (fun _ : Fin 1 => (5 : ℚ)) ++ encVec u0 ++ encRat 1 ++ [3] ++ ctx := ⟨_, rfl⟩
  have world : ∀ cv sv : ℚ, W = encGen x0 u0 ++ encRat cv ++ encRat sv ++ [3] →
      ∃ o : ℚ × ((Fin 1 → ℚ) × (Fin 0 → ℚ)) × ℚ × List ((Fin 1 → ℤ) × (Fin 0 → ℚ) × ℚ),
        o.1 = cv ∧ Run step inp W (encNat 1 ++ [3] ++ encNat 0 ++ [3] ++ encOracle o) := by
    intro cv sv hWe
    have hull : (0 < (((1 : ℚ) : ℝ)) ∧
        ((((1 : ℚ) : ℝ))⁻¹ • (ratPair (fun _ : Fin 1 => (5 : ℚ)) u0).1,
          (((1 : ℚ) : ℝ))⁻¹ • (ratPair (fun _ : Fin 1 => (5 : ℚ)) u0).2) ∈
          convexHull ℝ (Gen.toReal '' ({ratGen x0 u0} : Set (Gen 1 0)))) := by
      refine ⟨by norm_num, subset_convexHull ℝ _ ⟨ratGen x0 u0, rfl, ?_⟩⟩
      refine Prod.ext ?_ ?_
      · funext i; simp [Gen.toReal, ratGen, ratPair, hx0]
      · funext i; exact i.elim0
    have := H 1 0 ctx {ratGen x0 u0} {ratGen x0 u0} (fun _ => (cv : ℝ)) (fun _ => (sv : ℝ))
      (subset_refl _) (fun _ => W)
      (fun ε _ ax au => ⟨x0, u0, cv, sv, rfl, rfl, rfl, fun g hg => by
        rw [Set.mem_singleton_iff.1 hg], hWe ▸ hlen, hWe⟩)
      (fun _ => 5) u0 1 (Or.inr hull)
    obtain ⟨o, -, -, -, -, -, -, -, p8, p9, -, -, R, σ, q, st, -, hσ0, hr, hfin, -⟩ := this
    refine ⟨o, ?_, R, σ, q, st, by rw [hσ0, hinp], fun i hi => ⟨(hr i hi).1, (hr i hi).2.2.2⟩,
      hfin⟩
    rw [List.sum_map_mul_right, p8] at p9
    have : ((cv : ℚ) : ℝ) = o.1 := by simpa using p9
    exact_mod_cast this.symm
  obtain ⟨o1, e1, r1⟩ := world 1 (-2) hW
  obtain ⟨o2, e2, r2⟩ := world (1 / 3) 1 hW2
  have hfin := List.append_cancel_left (run_unique step inp W _ _ r1 r2)
  simp only [encOracle, e1, e2, enc_one, enc_third, List.append_assoc] at hfin
  simp at hfin
