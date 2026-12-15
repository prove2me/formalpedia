-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P16.concrete_sdp_representation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:59:40.938136+00:00
-- url     : https://prove2.me/submissions/324c290d-52d3-4954-931e-86407bb75b28

import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

open QAlgorithms Filter
open QAlgorithms.Papers.Independent.Extend50.P16
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)
open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)
open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)
open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

lemma extLog_eq (x : ℝ≥0∞) :
    extendedLogTwo x = ENNReal.logOrderIso x / ((Real.log 2 : ℝ) : EReal) := by
  unfold extendedLogTwo
  have h2 : Real.log 2 ≠ 0 := by positivity
  rw [EReal.div_eq_inv_mul, mul_comm]
  congr 1

lemma extLog_strictMono : StrictMono extendedLogTwo := by
  have hp : (0 : EReal) < ((Real.log 2 : ℝ) : EReal) := by
    exact_mod_cast (Real.log_pos (by norm_num : (1:ℝ) < 2))
  intro a b h
  rw [extLog_eq, extLog_eq]
  exact EReal.strictMono_div_right_of_pos hp (EReal.coe_ne_top _)
    (ENNReal.logOrderIso.strictMono h)

lemma extLog_surj : Function.Surjective extendedLogTwo := by
  have hp : (0 : EReal) < ((Real.log 2 : ℝ) : EReal) := by
    exact_mod_cast (Real.log_pos (by norm_num : (1:ℝ) < 2))
  intro y
  obtain ⟨x, hx⟩ := ENNReal.logOrderIso.surjective (y * ((Real.log 2 : ℝ) : EReal))
  refine ⟨x, ?_⟩
  rw [extLog_eq, hx]
  rw [EReal.div_eq_iff (ne_bot_of_gt hp) (EReal.coe_ne_top _) hp.ne']

def extLogIso : ℝ≥0∞ ≃o EReal :=
  StrictMono.orderIsoOfSurjective extendedLogTwo extLog_strictMono extLog_surj

lemma extLog_sInf (T : Set ℝ≥0∞) :
    extendedLogTwo (sInf T) = sInf (extendedLogTwo '' T) := by
  have := OrderIso.map_sInf extLogIso T
  change extendedLogTwo (sInf T) = _ at this
  rw [this, sInf_image]
  rfl

def blk {I : Type*} (X Y : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  fun p q => if p.1 = q.1 then (if p.1 = false then X p.2 q.2 else Y p.2 q.2) else 0

lemma blk_psd {I : Type*} [Fintype I] (X Y : Matrix I I ℂ) :
    (blk X Y).PosSemidef ↔ X.PosSemidef ∧ Y.PosSemidef := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h.submatrix (fun i : I => (false, i))
      convert this using 1
      ext i j; simp [blk]
    · have := h.submatrix (fun i : I => (true, i))
      convert this using 1
      ext i j; simp [blk]
  · rintro ⟨hX, hY⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext p q
      rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
      have h1 := congrFun (congrFun hX.1 i) j
      have h2 := congrFun (congrFun hY.1 i) j
      cases a <;> cases b <;> simp_all [blk, Matrix.conjTranspose_apply]
    · intro x
      have e : star x ⬝ᵥ (blk X Y *ᵥ x) =
          star (fun i => x (false, i)) ⬝ᵥ (X *ᵥ fun i => x (false, i)) +
          star (fun i => x (true, i)) ⬝ᵥ (Y *ᵥ fun i => x (true, i)) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blk]; ring
      rw [e]
      exact add_nonneg (hX.dotProduct_mulVec_nonneg _) (hY.dotProduct_mulVec_nonneg _)

lemma sdp_diff {A B : Type*} (rho S : BipMat A B) :
    sdpMap S - sdpC rho = blk (partialTranspose S - partialTranspose rho)
      (partialTranspose S + partialTranspose rho) := by
  ext p q
  rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
  cases a <;> cases b <;> simp [blk, sdpMap, sdpC, sub_eq_add_neg]

theorem solution {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (rho : BipMat A B) (hrho : IsDensityMatrix rho) :
    kappaEntanglement rho = extendedLogTwo (kappaSdpValue rho) := by
  unfold kappaEntanglement kappaSdpValue
  rw [extLog_sInf]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨S, ⟨hS, h1, h2⟩, rfl⟩
    refine ⟨_, ⟨S, hS, ?_, rfl⟩, ?_⟩
    · unfold LoewnerLE
      rw [sdp_diff, blk_psd]
      refine ⟨h2, ?_⟩
      unfold LoewnerLE at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    · simp [sdpD, logTwoReal]
  · rintro ⟨s, ⟨S, hS, h, rfl⟩, rfl⟩
    unfold LoewnerLE at h
    rw [sdp_diff, blk_psd] at h
    refine ⟨S, ⟨hS, ?_, h.1⟩, ?_⟩
    · unfold LoewnerLE
      simpa [sub_eq_add_neg, add_comm] using h.2
    · simp [sdpD, logTwoReal]
