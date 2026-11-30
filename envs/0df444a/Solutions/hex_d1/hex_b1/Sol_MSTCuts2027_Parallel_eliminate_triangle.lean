-- Prove2me | solution 1 for MSTCuts2027.Parallel.eliminate_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:58:49.837362+00:00
-- url     : https://prove2.me/submissions/332a55c4-bc11-48b8-bf01-95b3c6149a50

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_88.hex_af.Thm_MSTCuts2027_Parallel_triangle_cut_dichotomy

open MSTCuts2027.Parallel Prog

private theorem elim_op : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x u v p dest : ℕ),
    IsReady n σ → x < n → u < n → v < n → p + n ≤ wordBound n → dest ≤ wordBound n →
    ∃ o, Halts (machine P) algorithms Prog.pElim
        [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] σ o ∧
      o.store = { σ with mem := Function.update σ.mem dest (if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then (v : ℤ) else (u : ℤ)) } ∧
      o.reads ⊆ {Loc.word (p + x), Loc.word (p + u)} ∧ o.writes = {Loc.word dest} ∧
      o.work = 2 ∧ o.depth = 2 := by
  intro n P σ x u v p dest hσ hx hu hv hp hd
  have hW : wordBound n = (machine P).wordMax := rfl
  apply spec_of_halts (body := elimBody) rfl
  have hfr : ∀ i (k : ℕ), [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)].getD i 0 = k →
      frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] i = k := fun i k h => h
  set S : Finset Loc := {Loc.word (p + x), Loc.word (p + u)}
  have ev : ∀ (i k : ℕ), frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] i = (k : ℤ) →
      k ≤ wordBound n → EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
        (.var i) (k : ℤ) S := fun i k h hk => evalTo_natVar h hk
  have hpx : EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
      (.var 3 + .var 0) ((p + x : ℕ) : ℤ) S :=
    evalTo_natAdd (ev 3 p rfl (by omega)) (ev 0 x rfl (by omega)) (by simp [machine]; omega)
  have hpu : EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
      (.var 3 + .var 1) ((p + u : ℕ) : ℤ) S :=
    evalTo_natAdd (ev 3 p rfl (by omega)) (ev 1 u rfl (by omega)) (by simp [machine]; omega)
  have r1 := evalTo_read hpx (by simp [machine]; omega) (by simp [S]) (hσ.2 _)
  have r2 := evalTo_read hpu (by simp [machine]; omega) (by simp [S]) (hσ.2 _)
  have z := evalTo_natConst (M := machine P) (σ := σ)
    (vars := frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)]) (S := S) 0 (Nat.zero_le _)
  have c := evalTo_eq (evalTo_eq r1 z) (evalTo_eq r2 z)
  refine spec_ite c ?_
  by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0)
  · have : (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_pos this]
    refine spec_write (ev 4 dest rfl hd) hd (ev 2 v rfl (by omega)) ?_
    intro r hr r' hr'
    refine ⟨by simp [hc], ?_, rfl, rfl, rfl⟩
    exact Finset.union_subset hr' (hr.trans (by simp))
  · have : ¬ (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_neg this]
    refine spec_write (ev 4 dest rfl hd) hd (ev 1 u rfl (by omega)) ?_
    intro r hr r' hr'
    refine ⟨by simp [hc], ?_, rfl, rfl, rfl⟩
    exact Finset.union_subset hr' (hr.trans (by simp))

private theorem lam_triangle {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    {x u v : V} (hxu : x ≠ u) : min (lam F x v) (lam F u v) ≤ lam F x u := by
  obtain ⟨E, hE⟩ := exists_isMincut F hxu
  rw [lam_eq_of_isMincut F hE]
  have h1 := hE.1
  by_cases hs : Separates E x v
  · exact (min_le_left _ _).trans (lam_le_of_separates F hs)
  · have : Separates E u v := by unfold Separates at *; tauto
    exact (min_le_right _ _).trans (lam_le_of_separates F this)

private theorem elim_math {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) {u v x : V} {C : Finset V} (hC : IsMincut F u v C)
    (hside : x ∈ C ↔ u ∈ C) (hxu : x ≠ u) (hxv : x ≠ v) :
    (IsMincut F x v C ∨ ∀ D, IsMincut F x u D → IsMincut F x v D) ∧
      lam F x v ≤ lam F x u ∧ lam F x v ≤ lam F u v := by
  rcases triangle_cut_dichotomy F hF u v x hxu hxv C hC hside with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
  · refine ⟨Or.inl h2, ?_, h1.le⟩
    have := lam_triangle F (v := v) hxu
    rw [h1, min_self] at this; rw [h1]; exact this
  · refine ⟨Or.inr fun D hD => (h2 D).2 hD, ?_, h1.le⟩
    obtain ⟨E, hE⟩ := exists_isMincut F hxu
    have hE' := (h2 E).2 hE
    rw [lam_eq_of_isMincut F hE', lam_eq_of_isMincut F hE]

theorem solution :
    ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      ∀ (P : Oracle ℝ n) (σ : Store ℝ) (u v x : Fin n) (p dest : ℕ),
        IsReady n σ → p + n ≤ wordBound n → dest ≤ wordBound n →
        IsMincut F u v (cutAt n σ.mem p) → x ≠ u → x ≠ v →
        ∃ o : Outcome ℝ,
          Halts (machine P) algorithms Prog.pElim
            [((x : ℕ) : ℤ), ((u : ℕ) : ℤ), ((v : ℕ) : ℤ), (p : ℤ), (dest : ℤ)] σ o ∧
          o.work ≤ c ∧ o.depth ≤ c ∧
          ∃ a b : Fin n, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
            o.store.mem dest = ((a : ℕ) : ℤ) ∧
            (IsMincut F x a (cutAt n σ.mem p) ∨ ∀ D, IsMincut F x b D → IsMincut F x a D) ∧
            lam F x a ≤ lam F x b ∧ lam F x a ≤ lam F u v := by
  refine ⟨2, fun n F hF P σ u v x p dest hσ hp hd hC hxu hxv => ?_⟩
  obtain ⟨o, ho, hst, -, -, hw, hdp⟩ := elim_op n P σ x u v p dest hσ x.2 u.2 v.2 hp hd
  refine ⟨o, ho, hw.le, hdp.le, ?_⟩
  have hmem : ∀ w : Fin n, w ∈ cutAt n σ.mem p ↔ σ.mem (p + w) ≠ 0 := mem_cutAt σ.mem p
  have hdest : o.store.mem dest = if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then ((v : ℕ) : ℤ)
      else ((u : ℕ) : ℤ) := by rw [hst]; simp
  by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0)
  · have hside : x ∈ cutAt n σ.mem p ↔ u ∈ cutAt n σ.mem p := by
      rw [hmem, hmem]; exact not_congr hc
    obtain ⟨h1, h2, h3⟩ := elim_math F hF hC hside hxu hxv
    exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, by rw [hdest, if_pos hc], h1, h2, h3⟩
  · have hsep := hC.1
    have hside : x ∈ cutAt n σ.mem p ↔ v ∈ cutAt n σ.mem p := by
      have hc' : ¬ (x ∈ cutAt n σ.mem p ↔ u ∈ cutAt n σ.mem p) := by
        rw [hmem, hmem]; exact fun h => hc (not_congr h |>.symm.symm |> fun h' => by tauto)
      unfold Separates at hsep; tauto
    obtain ⟨h1, h2, h3⟩ := elim_math F hF ((isMincut_comm F u v _).1 hC) hside hxv hxu
    rw [lam_comm F v u] at h3
    exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, by rw [hdest, if_neg hc], h1, h2, h3⟩
