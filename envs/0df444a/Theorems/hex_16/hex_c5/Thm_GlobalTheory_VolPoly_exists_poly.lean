-- Prove2me | Theorems.hex_16.hex_c5.Thm_GlobalTheory_VolPoly_exists_poly
-- name    : GlobalTheory.VolPoly.exists_poly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:23:19.020345+00:00
-- url     : https://prove2.me/theorems/16c56cbb-51a6-51d5-94ad-f3906600a0b2
-- title:
--   Vol Poly: exists poly
-- statement:
--   The Vol Poly construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousPolynomialVolumePullbackCombina.lean#L160-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousPolynomialVolumePullbackCombina.lean#L160-L226

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVarietyStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolumeStatement
import Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProductsStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousPolynomialVolumePullbackCombina
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolPoly
open Filter Topology MvPolynomial
variable {I κ : Type} [Fintype I] [Fintype κ]
variable {g : ℕ} {V : (I → ℤ) → ℝ → Prop} {Am VA Eff : (I → ℤ) → Prop}

theorem GlobalTheory.VolPoly.exists_poly
    (dom : ∀ x y, Am x → ∀ᶠ t : ℕ in atTop, Eff (t • x - y) ∧ Am (t • x - y))
    (va : ∀ x, Am x → ∃ d : ℕ, 1 ≤ d ∧ VA (d • x))
    (uniq : ∀ x δ δ', V x δ → V x δ' → δ = δ')
    (mono : ∀ x x' δ δ', Eff (x' - x) → V x δ → V x' δ' → δ ≤ δ')
    (pow : ∀ x δ (a : ℕ), 1 ≤ a → V x δ → V (a • x) ((a : ℝ) ^ g * δ))
    (ex : ∀ x, Am x → ∃ δ, V x δ)
    (poly : ∀ (κ : Type) [Fintype κ] (η : Option κ → I → ℤ), (∀ k, VA (η k)) →
      ∃ Φ : MvPolynomial (Option κ) ℚ, Φ.IsHomogeneous g ∧
      ∀ n : Option κ → ℕ, (∀ k, 1 ≤ n k) → V (∑ k, (n k : ℤ) • η k) ((eval (fun k => (n k : ℚ)) Φ : ℚ) : ℝ)) :
    ∃ Φ : MvPolynomial I ℚ, Φ.IsHomogeneous g ∧ ∀ ε, Am ε → V ε ((eval (fun i => (ε i : ℚ)) Φ : ℚ) : ℝ) := by sorry
