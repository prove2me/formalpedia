-- Prove2me | Theorems.hex_06.hex_10.Thm_Formalism_L2_KerInert_beWInert_of_sigma
-- name    : Formalism.L2.KerInert.beWInert_of_sigma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:05.549864+00:00
-- url     : https://prove2.me/theorems/0610b1ff-e4c8-5fab-8c7c-ded748654c4d
-- title:
--   Ker Inert: be WInert of sigma
-- statement:
--   The Ker Inert construction uses the be WInert of sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeWInertOfSigma.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeWInertOfSigma.lean#L227-L228

import Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert

theorem Formalism.L2.KerInert.beWInert_of_sigma (hS : Dict.SigmaCurveInert) (hE : EndIntInert) (hN : PhNormOKInert) : BeWInert := by sorry
