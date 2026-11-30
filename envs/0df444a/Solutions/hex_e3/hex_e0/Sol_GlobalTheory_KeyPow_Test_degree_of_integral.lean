-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.degree_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:00.481984+00:00
-- url     : https://prove2.me/submissions/24f94557-4554-4633-8476-0bd4a9131559

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Theorems.hex_4a.hex_08.Thm_GlobalTheory_KeyPow_Test_isLocalModel_of_integral
import Theorems.hex_74.hex_61.Thm_GlobalTheory_KeyPow_exists_archNorms
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
open NumberField IsDedekindDomain
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution (hU : ThetaUnifAV) (h : KeyDegreeSt) {K : Type} [Field K] [NumberField K]
    (x₀ : KeyIn (𝓞 K)) : ∃ (x : KeyIn K) (nth nη : (K →+* ℂ) → ℝ), KeyPB x x₀ (algebraMap (𝓞 K) K) ∧
      (∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ IsArchNorm x' (nth σ) (nη σ)) ∧
      ∑ σ : K →+* ℂ, (4 * Real.log (nth σ) + 2 * Real.log (nη σ)) =
        2 * x.P.g * Module.finrank ℚ K * Real.log (2 * Real.pi) := by
  obtain ⟨x, hx⟩ := exists_keyPB_ring x₀ (algebraMap (𝓞 K) K)
  obtain ⟨nth, nη, hn⟩ := exists_archNorms hU x
  refine ⟨x, nth, nη, hx, hn, ?_⟩
  simpa using (h K x 0 0 nth nη (fun 𝔭 => ⟨1, 1, isLocalModel_of_integral x₀ x hx 𝔭, by simp, by simp⟩) hn).2.2
end GlobalTheory.KeyPow.Test
