-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.level_coordinates_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:14:18.900514+00:00
-- url     : https://prove2.me/submissions/8067724f-7e0c-4dde-b684-aa613e541a10

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_38.hex_fa.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_t_op_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.NF.TCoordComm := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' _ X l i
  exact ⟨fun Y a b => Formalism.FourierDecayAlt.P.NFx1.TC.t_op_comm X Y a b l i,
    fun j => (Formalism.FourierDecayAlt.P.NFx1.APL.op_fn X l i j).symm⟩
end Formalism.FourierDecayAlt.P
