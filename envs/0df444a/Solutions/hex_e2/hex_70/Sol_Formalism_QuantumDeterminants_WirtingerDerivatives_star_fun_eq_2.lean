-- Prove2me | solution 2 for Formalism.QuantumDeterminants.WirtingerDerivatives.star_fun_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:42:21.835125+00:00
-- url     : https://prove2.me/submissions/5fcf74ba-bb5e-4b3a-97ae-feca912e5106

import Definitions.hex_6a.hex_69.Def_Formalism_FormalDegreeBessel_StatementWR
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (k : Fin m) :
    (fun y : Fin m → ℂ => star (y k)) = fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (y k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
