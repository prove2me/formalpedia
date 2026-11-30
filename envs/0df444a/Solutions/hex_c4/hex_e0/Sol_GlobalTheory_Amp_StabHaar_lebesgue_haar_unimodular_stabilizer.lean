-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.lebesgue_haar_unimodular_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:52:58.819937+00:00
-- url     : https://prove2.me/submissions/82622e8f-8863-49b6-be98-23d05f22907a

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_29.hex_3d.Thm_GlobalTheory_Amp_StabHaar_isUnit_uIn
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_Amp_StabHaar_pEl_mul_neg
import Theorems.hex_35.hex_18.Thm_GlobalTheory_Amp_StabHaar_lebesgue_right_mul_invariant
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_Amp_StabHaar_isHaarOn_range
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_eb.hex_2b.Thm_GlobalTheory_HaarInversion_lintegral_inv_eq
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM
import Theorems.hex_77.hex_26.Thm_GlobalTheory_T_commonStabilizerSet_eq_range_normalForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → IsHaarOn (Rset k r g₀) (lebR0 k r j β) ∧ IsUnimod (Rset k r g₀) (lebR0 k r j β) := by
  intro k r j hj z z' g₀ β c hz hz' hT hg
  obtain ⟨e, hS⟩ := GlobalTheory.T.commonStabilizerSet_eq_range_normalForm k r j hj z z' g₀ β c hz hz' hT hg
  have hβ := hg.2.2.2.2.1
  rw [e] at hS ⊢
  have hH := isHaarOn_range (k := k) hβ
  have hR : ∀ s ∈ Set.range (rEl k r j β), (lebR0 k r j β).map (rmulM s) = lebR0 k r j β := by
    rintro _ ⟨q, rfl⟩
    exact lebesgue_right_mul_invariant hβ q
  refine ⟨hH, hR, ?_⟩
  have hG : PI.IsMatGroup (Set.range (rEl k r j β)) := by
    refine ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, fun a ha => ⟨hS.2.2.2.2 a ha, Matrix.mul_nonsing_inv _ ?_⟩⟩
    obtain ⟨q, rfl⟩ := ha
    rw [rEl, Matrix.det_mul]
    exact (isUnit_uIn β q.1).mul (Matrix.isUnit_det_of_right_inverse (pEl_mul_neg _ _))
  ext s hs
  have := GlobalTheory.HaarInversion.lintegral_inv_eq _ _ _ hG hH hR (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at this
  rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) measurable_invM]
  exact this
end GlobalTheory.Amp.StabHaar
