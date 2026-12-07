-- Prove2me | solution 1 for GlobalTheory.T.exists_lastStep_thetaLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:07:09.510398+00:00
-- url     : https://prove2.me/submissions/3c79d369-17da-4692-8720-53c79645daf3

import Mathlib
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLift
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_d6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLiftStatement
import Theorems.hex_ef.hex_bf.Thm_GlobalTheory_Twist_LastStepLift_exists_lastStep_lift
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.IsChainW → R.ex_ioX := by
  first | exact @GlobalTheory.Twist.LastStepLift.exists_lastStep_lift | exact GlobalTheory.Twist.LastStepLift.exists_lastStep_lift | (intros; apply GlobalTheory.Twist.LastStepLift.exists_lastStep_lift <;> assumption)
end _root_.GlobalTheory.T
