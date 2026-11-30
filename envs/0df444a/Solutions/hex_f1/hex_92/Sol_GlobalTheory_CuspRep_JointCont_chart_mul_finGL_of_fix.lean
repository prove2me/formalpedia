-- Prove2me | solution 1 for GlobalTheory.CuspRep.JointCont.chart_mul_finGL_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:24.359684+00:00
-- url     : https://prove2.me/submissions/c9134d0e-3c11-46b3-bfb9-6478997e3f4c

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CuspRep.JointCont
theorem _root_.solution (φ : Sm E a) (h : GA E a) (k : GL (Fin a) (Af E)) (hk : finRep E a k φ = φ) :
    chart φ.1 (h * finGL E a k) = chart φ.1 h := by
  rw [← chart_rt_fin]
  congr 1
  funext z
  exact congrArg (fun ψ : Sm E a => ψ.1 z) hk
end GlobalTheory.CuspRep.JointCont
