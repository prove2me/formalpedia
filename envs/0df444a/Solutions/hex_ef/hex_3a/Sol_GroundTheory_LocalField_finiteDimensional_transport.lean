-- Prove2me | solution 1 for GroundTheory.LocalField.finiteDimensional_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:41.041838+00:00
-- url     : https://prove2.me/submissions/24a3b8c1-3106-4865-a36d-3bf8947ba497

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' A B : Type*} [Field K] [Field K'] [Field A] [Field B] [Algebra K A] [Algebra K' B]
  (e : K ≃+* K') (f : A ≃+* B) (hf : ∀ x : K, f (algebraMap K A x) = algebraMap K' B (e x))
include e f hf
namespace GroundTheory.LocalField
theorem _root_.solution [FiniteDimensional K A] : FiniteDimensional K' B :=
  Module.Finite.of_equiv_equiv e f (comp_algebraMap_transport e f hf)
end GroundTheory.LocalField
