-- Prove2me | solution 2 for GlobalTheory.JR.HermInv.mul_starU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:21.323311+00:00
-- url     : https://prove2.me/submissions/ba2a8c54-fb96-4a14-8140-e431f9999d08

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_cd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActionHermitianInvariantsTransitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.HermInv
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
variable {r : ℕ}
theorem solution (g : Matrix.unitaryGroup (Fin r) E) : g.1 * star g.1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
