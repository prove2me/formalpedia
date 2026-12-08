-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.mem_unitBallRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:18.943008+00:00
-- url     : https://prove2.me/submissions/ff8bcc1c-1a87-4db6-b558-6f4c0ca19345

import Mathlib
import Definitions.hex_4b.hex_b6.Def_ReciprocityTheory_SemistableReduction_ComapInclusionIsLocalHom
import Definitions.hex_f3.hex_b6.Def_ReciprocityTheory_SemistableReduction_ExistsTorusPointOneLeNormSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MvPolynomial
theorem solution {K : Type*} [NormedField K] [IsUltrametricDist K] (x : K) :
    x ∈ unitBallRing K ↔ ‖x‖ ≤ 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold unitBallRing; first | tauto | simp_all | grind | aesop)
