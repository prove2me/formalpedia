-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.tape_block_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:56.486373+00:00
-- url     : https://prove2.me/submissions/f9736dd4-e8f5-41e1-86f1-2aa06c7f60ca

import Mathlib
import Definitions.hex_0d.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_RAM
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits

open MeasureTheory
open scoped ENNReal

namespace SubsetSumPartialMatch.SubsetSum
namespace TapeProb

lemma coin_singleton (b : Bool) : coinMeasure {b} = 2⁻¹ := by
  unfold coinMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma idx_inj {u off : ℕ} {j j' : ℕ} {i i' : ℕ} (hi : i < u) (hi' : i' < u)
    (h : off + j * u + i = off + j' * u + i') : j = j' ∧ i = i' := by
  have h1 : j * u + i = j' * u + i' := by omega
  have hj : j = j' := by
    have e1 : (j * u + i) / u = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
    have e2 : (j' * u + i') / u = j' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi', zero_add]
    rw [← e1, ← e2, h1]
  subst hj
  exact ⟨rfl, by omega⟩

/-- The piece of tape where every block equals a prescribed value. -/
lemma piece_measure (u m off : ℕ) (s : Fin m → Fin u → Bool) :
    tapeMeasure {ω | ∀ j : Fin m, tapeBlock ω off u j = s j} = (2⁻¹) ^ (m * u) := by
  classical
  let g : Fin m × Fin u → ℕ := fun p => off + (p.1 : ℕ) * u + p.2
  have ginj : Function.Injective g := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain ⟨h1, h2⟩ := idx_inj i.2 i'.2 h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let T : Finset ℕ := Finset.univ.image g
  let t : ℕ → Set Bool := fun k => {b | ∀ p, g p = k → b = s p.1 p.2}
  have hset : {ω : ℕ → Bool | ∀ j : Fin m, tapeBlock ω off u j = s j} = Set.pi (T : Set ℕ) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, forall_exists_index, T, t]
    constructor
    · rintro h k p rfl q hq
      have := ginj hq; subst this
      exact (congrFun (h q.1) q.2)
    · intro h j
      funext i
      exact h _ (j, i) rfl (j, i) rfl
  rw [tapeMeasure, hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hk : ∀ k ∈ T, coinMeasure (t k) = 2⁻¹ := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hk
    have : t (g p) = {s p.1 p.2} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, t]
      constructor
      · intro h; exact h p rfl
      · rintro rfl q hq; have := ginj hq; subst this; rfl
    rw [this, coin_singleton]
  rw [Finset.prod_congr rfl hk, Finset.prod_const, Finset.card_image_of_injective _ ginj]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

theorem tape_block_product (u m off : ℕ) (S : Fin m → Finset (Fin u → Bool)) :
    tapeMeasure {ω | ∀ j : Fin m, tapeBlock ω off u j ∈ S j} =
      ∏ j, ((S j).card : ℝ≥0∞) / 2 ^ u := by
  classical
  have hset : {ω : ℕ → Bool | ∀ j : Fin m, tapeBlock ω off u j ∈ S j} =
      ⋃ s ∈ Fintype.piFinset S, {ω | ∀ j : Fin m, tapeBlock ω off u j = s j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Fintype.mem_piFinset, exists_prop]
    constructor
    · intro h; exact ⟨fun j => tapeBlock ω off u j, h, fun _ => rfl⟩
    · rintro ⟨s, hs, h⟩ j; rw [h j]; exact hs j
  rw [hset, measure_biUnion_finset]
  · simp_rw [piece_measure]
    rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm u m]
  · intro s _ s' _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext j
    rw [← h1 j, ← h2 j]
  · intro s _
    have : {ω : ℕ → Bool | ∀ j : Fin m, tapeBlock ω off u j = s j} =
        ⋂ j : Fin m, ⋂ i : Fin u, {ω | ω (off + (j : ℕ) * u + i) = s j i} := by
      ext ω; simp [tapeBlock, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const

end TapeProb
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum in
theorem solution (u m off : ℕ) (S : Fin m → Finset (Fin u → Bool)) :
    tapeMeasure {ω | ∀ j : Fin m, tapeBlock ω off u j ∈ S j} =
      ∏ j, ((S j).card : ℝ≥0∞) / 2 ^ u :=
  TapeProb.tape_block_product u m off S
