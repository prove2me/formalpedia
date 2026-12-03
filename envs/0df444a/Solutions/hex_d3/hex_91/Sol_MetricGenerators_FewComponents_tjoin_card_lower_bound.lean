-- Prove2me | solution 1 for MetricGenerators.FewComponents.tjoin_card_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:06:26.83816+00:00
-- url     : https://prove2.me/submissions/6c721bc4-8f8b-4d09-b57e-5ccd542cf87f

import Mathlib
import Definitions.hex_65.hex_8a.Def_MetricGenerators_FewComponents_TJoin
import Definitions.hex_41.hex_69.Def_MetricGenerators_FewComponents_Gadget

open scoped BigOperators
open MetricGenerators.FewComponents

set_option autoImplicit false

theorem solution (q : ℕ) (H : Finset (Fin q × Fin q × Fin q))
    (F : Finset (Sym2 (GVert q H))) (hF : IsTJoin (gadget q H) (gadgetT q H) F) :
    4 * q ≤ F.card ∧ (F.card = 4 * q ↔ ∀ t ∈ gadgetT q H, edgeDeg F t = 1) := by
  classical
  have hinj : Function.Injective
      (GVert.t : (Fin 4 × Fin q) → GVert q H) := by
    intro a b hab
    exact GVert.t.inj hab
  have htcard : (gadgetT q H).card = 4 * q := by
    unfold gadgetT
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hedge : ∀ e : Sym2 (GVert q H), e ∈ (gadget q H).edgeSet →
      (∑ t ∈ gadgetT q H, if t ∈ e then (1 : ℕ) else 0) = 1 := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y hxy
    change gadgetAdj x y at hxy
    unfold gadgetT
    rw [Finset.sum_image hinj.injOn]
    cases x <;> cases y <;> simp_all [gadgetAdj, Sym2.mem_iff]
  have hsum : (∑ t ∈ gadgetT q H, edgeDeg F t) = F.card := by
    calc
      (∑ t ∈ gadgetT q H, edgeDeg F t) =
          ∑ t ∈ gadgetT q H, ∑ e ∈ F, if t ∈ e then (1 : ℕ) else 0 := by
        simp only [edgeDeg, Finset.card_filter]
      _ = ∑ e ∈ F, ∑ t ∈ gadgetT q H, if t ∈ e then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ _e ∈ F, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        exact hedge e (hF.1 he)
      _ = F.card := by simp
  have hdeg : ∀ t ∈ gadgetT q H, 1 ≤ edgeDeg F t := by
    intro t ht
    obtain ⟨k, hk⟩ := (hF.2 t).mpr ht
    omega
  have hle : (gadgetT q H).card ≤ ∑ t ∈ gadgetT q H, edgeDeg F t := by
    calc
      (gadgetT q H).card = ∑ _t ∈ gadgetT q H, (1 : ℕ) :=
        Finset.card_eq_sum_ones _
      _ ≤ ∑ t ∈ gadgetT q H, edgeDeg F t := Finset.sum_le_sum hdeg
  constructor
  · simpa only [htcard, hsum] using hle
  · constructor
    · intro hcard t ht
      have heq : (∑ _t ∈ gadgetT q H, (1 : ℕ)) =
          ∑ t ∈ gadgetT q H, edgeDeg F t := by
        rw [hsum, hcard]
        simp [htcard]
      exact ((Finset.sum_eq_sum_iff_of_le hdeg).mp heq t ht).symm
    · intro hall
      calc
        F.card = ∑ t ∈ gadgetT q H, edgeDeg F t := hsum.symm
        _ = ∑ _t ∈ gadgetT q H, (1 : ℕ) := Finset.sum_congr rfl hall
        _ = 4 * q := by simp [htcard]
