-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.integrable_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:23:50.532803+00:00
-- url     : https://prove2.me/submissions/bbc7e2ff-fd30-439f-96ed-b33af8e62fac

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution {f : U2 → ℂ} (hf : Continuous f) : Integrable f μK :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable μK
end GroundTheory.Automorphic.ArchWhittakerC.PW
