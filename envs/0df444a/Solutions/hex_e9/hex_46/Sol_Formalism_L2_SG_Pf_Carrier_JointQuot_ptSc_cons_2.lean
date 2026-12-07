-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Carrier.JointQuot.ptSc_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:34:39.450166+00:00
-- url     : https://prove2.me/submissions/be08a9ea-51c4-46b5-9a30-cbc819be585a

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
variable {K : Type*} [Zero K]
theorem solution (t : K) (s : ℕ) (bs : List (K × ℕ)) (a : ℕ) :
    ptSc ((t, s) :: bs) a = if a < s then t else ptSc bs (a - s) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
