-- Prove2me | solution 2 for GlobalTheory.DualPairCheck.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:07.492478+00:00
-- url     : https://prove2.me/submissions/b829e289-dcc6-4c66-99d9-4267582bf5a2

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (e : D.host.E) : cA D (incA D e) = incA D (star e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
