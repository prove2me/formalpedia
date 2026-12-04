-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.rpow_le_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:10:00.393637+00:00
-- url     : https://prove2.me/submissions/c54abf9f-affa-427b-9644-571b53f1e13f

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {s M : ℝ} (hs : 1 ≤ s) : s ^ M ≤ s ^ max M 0 :=
  Real.rpow_le_rpow_of_exponent_le hs (le_max_left _ _)
end GroundTheory.Automorphic.GJGlobal
