-- Prove2me | Theorems.hex_22.hex_aa.Thm_GlobalTheory_LocSW_continuous_psiAt
-- name    : GlobalTheory.LocSW.continuous_psiAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:04.702482+00:00
-- url     : https://prove2.me/theorems/22aa89ed-06f7-5286-9e38-f6aa642dab7b
-- title:
--   Loc SW: continuous psi At
-- statement:
--   The Loc SW construction uses the continuous psi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMemSecFinHyperbolic.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMemSecFinHyperbolic.lean#L42-L43

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCompactUnderWittChart
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Definitions.hex_53.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EventuallyMemIntMatIff
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_78.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdMulShift
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
import Definitions.hex_c9.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMemSecFinHyperbolic
import Theorems.hex_28.hex_88.Thm_GlobalTheory_SchrSB_continuous_psiAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}

theorem GlobalTheory.LocSW.continuous_psiAt {ψ : AddChar (AF F) ℂ} (hψ : Continuous ψ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (LatVac.psiAt ψ v) := by sorry
