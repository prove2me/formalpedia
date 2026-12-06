-- Prove2me | solution 2 for GlobalTheory.T.exists_cmQuadratic_adjoin_sqrt_neg_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:17.410364+00:00
-- url     : https://prove2.me/submissions/a38882d9-6abe-4ac5-9926-9ae131473ddf

import Mathlib
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmQuadraticAdjoinSqrtNegNat
import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_74.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmQuadraticAdjoinSqrtNegNatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_55.Thm_GlobalTheory_CMSqrtNeg_exists_qcm_adjoin_sqrt_neg
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (p : ℕ), 0 < p → ∀ δ : Ω, δ ^ 2 = -(p : Ω) → δ ∉ Set.range (algebraMap E Ω) → ∃ Q : GlobalTheory.RealGal.QCM E Ω, Q.K = IntermediateField.adjoin E {δ} := by
  first | exact @GlobalTheory.CMSqrtNeg.exists_qcm_adjoin_sqrt_neg | exact GlobalTheory.CMSqrtNeg.exists_qcm_adjoin_sqrt_neg | (intros; apply GlobalTheory.CMSqrtNeg.exists_qcm_adjoin_sqrt_neg <;> assumption)
end _root_.GlobalTheory.T
