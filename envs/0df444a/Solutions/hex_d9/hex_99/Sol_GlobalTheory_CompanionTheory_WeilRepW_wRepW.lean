-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilRepW.wRepW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:24.520245+00:00
-- url     : https://prove2.me/submissions/7f94c904-5c1d-442d-b75d-b85e851d7c92

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesisStatement
import Definitions.hex_bc.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesisStatement
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesis
import Theorems.hex_7f.hex_90.Thm_GlobalTheory_CompanionTheory_WeilRepW_rep_w
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_96.hex_31.Thm_GlobalTheory_CompanionTheory_NormModulus_valuativeExtension_of_continuous
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_CompanionTheory_SplitRep_chi_add
import Theorems.hex_6e.hex_c5.Thm_GlobalTheory_CompanionTheory_SplitRep_modulus_neg_one
import Theorems.hex_b2.hex_89.Thm_GlobalTheory_CompanionTheory_SplitRep_rep_w
import Theorems.hex_b8.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_continuous_norm_of
import Theorems.hex_52.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSB_isLocallyConstant_char
import Theorems.hex_c6.hex_71.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_comp
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_mul
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_valuativeExtension_of_continuous
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_f7.hex_26.Thm_GlobalTheory_T_weil_gauss_constant_hypothesis
import Theorems.hex_60.hex_c4.Thm_GlobalTheory_T_weil_gauss_sum_existence_hypothesis
import Theorems.hex_25.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilRepW
open GlobalTheory.CompanionTheory.WeilSB (sb_comp sb_mul isLocallyConstant_char continuous_norm_of)
open GlobalTheory.CompanionTheory.SplitRep (chi_add modulus_neg_one modulus_neg')
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.WeilRepW
theorem _root_.solution : Ad3.K.GL2LocalData.WRepW := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hfr hcont σ hσ η hη g hg Φ hΦ
  haveI : Fact (Module.finrank F E = 2) := ⟨hfr⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : ValuativeExtension F E := GlobalTheory.CompanionTheory.WeilSB.valuativeExtension_of_continuous hcont
  haveI : Algebra.IsSeparable F E := inferInstance
  have hσc : σ = conj F E := (eq_one_or_eq_conj σ).resolve_left hσ
  subst hσc
  obtain ⟨γ, hγ⟩ := GlobalTheory.T.weil_gauss_sum_existence_hypothesis F χ hχ hχ1 E hfr hcont _ hσ η hη
  have hl : γ = lamE E χ η := GlobalTheory.T.weil_gauss_constant_hypothesis F χ hχ hχ1 E hfr hcont _ hσ η hη γ hγ
  subst hl
  exact rep_w hχ hχ1 hcont hη hγ hg hΦ
end GlobalTheory.CompanionTheory.WeilRepW
