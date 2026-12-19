-- Prove2me | Theorems.hex_38.hex_a6.Thm_UpperTheory_Esk_ArchimedeanConjugationLemmas_conj_deriv
-- name    : UpperTheory.Esk.ArchimedeanConjugationLemmas.conj_deriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:48:24.669099+00:00
-- url     : https://prove2.me/theorems/38a649c4-45e2-586b-83bc-d57bf8eb943f
-- title:
--   Archimedean Conjugation Lemmas: conj deriv
-- statement:
--   The Archimedean Conjugation Lemmas construction uses the conj deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AffOneZero.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AffOneZero.lean#L42-L45

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Definitions.hex_e7.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Trzero
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinSmoothContinuous
import Definitions.hex_66.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PeriodicIntegralFundamentalDomainInvariant
import Definitions.hex_f5.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinPeriodDerivative
import Definitions.hex_81.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermUpperBlock
import Definitions.hex_96.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermOfPeriodMeanOfUpperBlock
import Definitions.hex_e3.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermAutomorphy
import Definitions.hex_20.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinLieAlgebraAction
import Definitions.hex_14.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AffOneZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Eis
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ArchimedeanConjugationLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
omit [IsTotallyReal F]

theorem UpperTheory.Esk.ArchimedeanConjugationLemmas.conj_deriv (h : GL (Fin 2) (TR.Rinf F)) (a : ℝ → GL (Fin 2) (TR.Rinf F)) (X : Matrix (Fin 2) (Fin 2) (TR.Rinf F))
    (ha : HasDerivAt (fun t => TR.toL (a t).val) (TR.toL X) 0) :
    HasDerivAt (fun t => TR.toL (h⁻¹ * a t * h).val) (TR.toL ((h⁻¹).val * X * h.val)) 0 := by sorry
