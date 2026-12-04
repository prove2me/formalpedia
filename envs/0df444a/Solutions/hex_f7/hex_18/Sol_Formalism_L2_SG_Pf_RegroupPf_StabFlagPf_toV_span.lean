-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.StabFlagPf.toV_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:29:56.381096+00:00
-- url     : https://prove2.me/submissions/291f2dec-0f5f-4e88-ac58-c86213e69d59

import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6d.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabFlag
import Theorems.hex_41.hex_88.Thm_Formalism_L2_SG_Pf_Vanish2_tr_span
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
open Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
open Matrix
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
theorem _root_.solution {T : Set (Fin X.B.I.n → X.B.I.E)} {w : Fin X.B.I.n → X.B.I.E}
    (hw : w ∈ Submodule.span X.B.I.E T) :
    Formalism.L2.SG.Pf.Level.toV X w ∈ Submodule.span D.host.E (Formalism.L2.SG.Pf.Level.toV X '' T) :=
  Formalism.L2.SG.Pf.Vanish2.tr_span X.ιE.toRingHom (toVHom X) (fun c x => Formalism.L2.SG.Pf.Level.toV_smul X c x) hw
end Formalism.L2.SG.Pf.RegroupPf.StabFlagPf
