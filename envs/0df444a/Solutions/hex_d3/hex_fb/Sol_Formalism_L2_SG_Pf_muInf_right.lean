-- Prove2me | solution 1 for Formalism.L2.SG.Pf.muInf_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:23:07.769943+00:00
-- url     : https://prove2.me/submissions/c0f93d7f-b47e-4243-bd56-ed0785678143

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : (ProjRows.muInf I).IsMulRightInvariant := by
  first
  | infer_instance
  | (unfold ProjRows.muInf; infer_instance)
  | (unfold Formalism.L2.SG.ProjRows.muInf Formalism.REAL.muG; infer_instance)
end Formalism.L2.SG.Pf
