-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelChar.lin_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:11:40.071548+00:00
-- url     : https://prove2.me/submissions/5b51cfc8-afc2-436d-abe2-82f8221e5394

import Theorems.hex_89.hex_4b.Thm_P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2
import Mathlib
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_0b.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LinBound
import Definitions.hex_c1.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPf
import Theorems.hex_9c.hex_61.Thm_Formalism_FourierDecayAlt_P_Sz4_lin_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.RelChar
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℂ →ₗ[ℂ] ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Matrix ι ι ℂ) (C : ℝ), (∀ i j, ‖B i j‖ ≤ C) → ‖L B‖ ≤ K * C := by
  first | exact _root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 .. | (apply _root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 <;> assumption) | (intros; apply _root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 <;> assumption) | (intros; apply @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 <;> first | assumption | infer_instance) | exact @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 ι ‹_› ‹_› L | exact @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 ι ‹_› ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 ι ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qj19_lin_bound__4cd42ebca5d2 ι
end Formalism.L2.SG.Pf.RelChar
