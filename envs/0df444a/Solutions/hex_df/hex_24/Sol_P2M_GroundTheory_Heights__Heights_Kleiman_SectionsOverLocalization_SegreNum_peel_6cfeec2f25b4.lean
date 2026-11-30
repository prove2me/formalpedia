-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:40.29549+00:00
-- url     : https://prove2.me/submissions/2a57b8e2-cd14-4638-bf6c-46fc759ed26e

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_bc.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_exists_ne_zero_of_weight_5a7775875f5d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution {a : (Σ k, ι k) →₀ ℕ} {d : K → ℕ} {k : K}
    (h : Finsupp.weight (NumbersDVR.blockWeight ι) a = d + Pi.single k 1) :
    ∃ i, ∃ a' : (Σ k, ι k) →₀ ℕ, a = a' + Finsupp.single ⟨k, i⟩ 1 ∧
      Finsupp.weight (NumbersDVR.blockWeight ι) a' = d := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_weight (a := a) (k := k) (by rw [h]; simp)
  have e : a = (a - Finsupp.single ⟨k, i⟩ 1) + Finsupp.single ⟨k, i⟩ 1 :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))).symm
  refine ⟨i, a - Finsupp.single ⟨k, i⟩ 1, e, ?_⟩
  have h2 := h
  rw [e, map_add, Finsupp.weight_single, one_smul] at h2
  exact add_right_cancel h2
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
