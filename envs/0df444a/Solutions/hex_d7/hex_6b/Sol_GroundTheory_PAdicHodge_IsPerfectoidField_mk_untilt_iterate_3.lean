-- Prove2me | solution 3 for GroundTheory.PAdicHodge.IsPerfectoidField.mk_untilt_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:10.060282+00:00
-- url     : https://prove2.me/submissions/f0d453a4-c295-4090-ac9b-9962ba47fcf8

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_37.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeSpanSingletonOfForallMemEq
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
theorem solution (x : 𝒪♭) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : 𝒪)})
      (PreTilt.untilt ((frobeniusEquiv 𝒪♭ p).symm^[n] x)) = PreTilt.coeff n x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PreTilt.untilt; try unfold frobeniusEquiv; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
