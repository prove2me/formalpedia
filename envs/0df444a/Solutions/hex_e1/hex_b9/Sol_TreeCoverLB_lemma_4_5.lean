-- Prove2me | solution 1 for TreeCoverLB.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:25:53.030838+00:00
-- url     : https://prove2.me/submissions/4dfbb8f6-cb68-4776-a069-8c129de6e639

import Mathlib
import Definitions.hex_9a.hex_b8.Def_TreeCoverLB_realization
import Definitions.hex_8a.hex_c6.Def_TreeCoverLB_EJoin
import Definitions.hex_07.hex_26.Def_TreeCoverLB_scaledCone

section
open Classical

namespace TreeCoverLB

theorem chk_lemma_4_5 (p : ℕ) [Fact p.Prime] (d r : ℕ) (hr : 1 ≤ r) :
    ∀ z ∈ scaledCone (EJoin d (ZMod p)) r, ∀ z' ∈ scaledCone (EJoin d (ZMod p)) r,
      ∀ a : ZMod p, a ≠ 0 →
        Real.sqrt (2 / ((d : ℝ) + 1)) * radial z ≤ euclid z (ejoinAct a z) ∧
        |radial z - radial z'| ≤ Real.sqrt ((p : ℝ) * ((d : ℝ) + 1)) * euclid z z' := by
  intro z hz z' hz' a ha
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ⟨ht0, -⟩, x, ⟨hx0, hx1, hxs⟩, rfl⟩ := hz
    have hrad : radial (t • x) = t := by
      simp [radial, ← Finset.mul_sum, hx1]
    rw [hrad]
    -- support of x
    set S : Finset (Fin (d + 1) × ZMod p) := supp x with hS
    have hinj : Set.InjOn Prod.fst (S : Set (Fin (d + 1) × ZMod p)) := hxs
    have hcard : S.card ≤ d + 1 := by
      have := Finset.card_le_card_of_injOn Prod.fst (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) hinj
      simpa using this
    have hxS : ∀ v, v ∉ S → x v = 0 := by
      intro v hv
      have : ¬ 0 < x v := by
        intro h; exact hv (by simp [hS, supp, h])
      exact le_antisymm (not_lt.mp this) (hx0 v)
    have hcross : ∑ v, (t • x) v * (t • x) (v.1, -a + v.2) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : v ∈ S
      · by_cases h2 : ((v.1, -a + v.2) : Fin (d + 1) × ZMod p) ∈ S
        · exfalso
          have := hinj h1 h2 rfl
          have h3 : v.2 = -a + v.2 := by
            have := congrArg Prod.snd this
            simpa using this
          apply ha
          have : -a = 0 := by
            have h4 := h3
            have : -a + v.2 = 0 + v.2 := by rw [← h4, zero_add]
            exact add_right_cancel this
          simpa using this
        · simp [hxS _ h2]
      · simp [hxS _ h1]
    have hsq : euclid (t • x) (ejoinAct a (t • x)) ^ 2 = 2 * ∑ v, ((t • x) v) ^ 2 := by
      unfold euclid
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      have e1 : ∑ v : Fin (d + 1) × ZMod p, ((t • x) v - ejoinAct a (t • x) v) ^ 2
          = ∑ v, ((t • x) v) ^ 2 - 2 * ∑ v, (t • x) v * (t • x) (v.1, -a + v.2)
            + ∑ v : Fin (d + 1) × ZMod p, ((t • x) (v.1, -a + v.2)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        simp only [ejoinAct]; ring
      have e2 : ∑ v : Fin (d + 1) × ZMod p, ((t • x) (v.1, -a + v.2)) ^ 2
          = ∑ v, ((t • x) v) ^ 2 := by
        let e : Fin (d + 1) × ZMod p ≃ Fin (d + 1) × ZMod p :=
          (Equiv.refl _).prodCongr (Equiv.addLeft (-a))
        exact Equiv.sum_comp e (fun v => ((t • x) v) ^ 2)
      rw [e1, e2, hcross]; ring
    have hcs : t ^ 2 ≤ (d + 1 : ℝ) * ∑ v, ((t • x) v) ^ 2 := by
      have h1 : (∑ v ∈ S, (t • x) v) = t := by
        have h0 : (∑ v ∈ S, (t • x) v) = radial (t • x) := by
          unfold radial
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          simp [hxS v hv]
        rw [h0, hrad]
      have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (t • x) v)
      rw [h1] at h2
      have h3 : ∑ v ∈ S, ((t • x) v) ^ 2 ≤ ∑ v, ((t • x) v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have h4 : (S.card : ℝ) ≤ d + 1 := by exact_mod_cast hcard
      calc t ^ 2 ≤ S.card * ∑ v ∈ S, ((t • x) v) ^ 2 := h2
        _ ≤ (d + 1 : ℝ) * ∑ v, ((t • x) v) ^ 2 := by
          apply mul_le_mul h4 h3 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    have hD : (0 : ℝ) < d + 1 := by positivity
    have key : Real.sqrt (2 / ((d : ℝ) + 1)) * t ≤ Real.sqrt (euclid (t • x) (ejoinAct a (t • x)) ^ 2) := by
      have e : Real.sqrt (2 / ((d : ℝ) + 1)) * t = Real.sqrt (2 / ((d : ℝ) + 1) * t ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht0]
      rw [e]
      apply Real.sqrt_le_sqrt
      rw [hsq]
      have : 2 / ((d : ℝ) + 1) * t ^ 2 ≤ 2 / ((d : ℝ) + 1) * ((d + 1 : ℝ) * ∑ v, ((t • x) v) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      calc 2 / ((d : ℝ) + 1) * t ^ 2 ≤ _ := this
        _ = _ := by field_simp
    have hnn : 0 ≤ euclid (t • x) (ejoinAct a (t • x)) := Real.sqrt_nonneg _
    rwa [Real.sqrt_sq hnn] at key
  · have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1) × ZMod p)))
      (f := fun v => z v - z' v)
    have hc : ((Finset.univ : Finset (Fin (d + 1) × ZMod p)).card : ℝ) = (p : ℝ) * ((d : ℝ) + 1) := by
      simp [Finset.card_univ, ZMod.card]; ring
    rw [hc] at h
    have hrs : radial z - radial z' = ∑ v, (z v - z' v) := by
      simp [radial, Finset.sum_sub_distrib]
    rw [hrs]
    unfold euclid
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt h

end TreeCoverLB
end

theorem solution : type_of% @TreeCoverLB.chk_lemma_4_5 := @TreeCoverLB.chk_lemma_4_5
