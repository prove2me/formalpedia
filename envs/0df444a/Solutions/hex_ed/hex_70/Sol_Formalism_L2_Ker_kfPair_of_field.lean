-- Prove2me | solution 1 for Formalism.L2.Ker.kfPair_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:17.990278+00:00
-- url     : https://prove2.me/submissions/a62cc172-45c7-42bd-ac2d-242595ecc873

import Mathlib
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
namespace Formalism.L2.Ker
theorem _root_.solution {D : D7} {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw) {u : D.what₂.Word} {μ : D.what₂.Tup}
    {O : GL3Theta.LiftObj D (D.chTw u μ)} {w : D.what₂.places.Pl} (T : GL3Columns.KFTie E O w) (hw : LevFree Dx u μ w) (hU : T.UnIs) : T.kfPair :=
  fun i hi c c' v v' h I => by
    rw [← hU i hi c c']
    exact E.kform u μ w hw i hi c c' v v' h I
end Formalism.L2.Ker
