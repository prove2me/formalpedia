-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.integral_mul_left_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:58:49.312533+00:00
-- url     : https://prove2.me/submissions/78e6ad51-4085-450d-b613-31ad28997fcc

import Mathlib
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix MeasureTheory
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U2 → E)
    (g : U2) : ∫ k, f (g * k) ∂μK = ∫ k, f k ∂μK :=
  integral_mul_left_eq_self f g
end GroundTheory.Automorphic.ArchWhittakerC
