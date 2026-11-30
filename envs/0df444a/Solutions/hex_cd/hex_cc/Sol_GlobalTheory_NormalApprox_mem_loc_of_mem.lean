-- Prove2me | solution 1 for GlobalTheory.NormalApprox.mem_loc_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:44.872842+00:00
-- url     : https://prove2.me/submissions/25ddabaf-79a4-413d-8a57-7c292d5ccba5

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Theorems.hex_42.hex_fc.Thm_GlobalTheory_NormalApprox_gen_le_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution (S : Finset T) {x : T} (hx : x ∈ S) : x ∈ loc S :=
  norm_le_loc S (gen_le_norm S (Algebra.subset_adjoin (Finset.mem_coe.mpr hx)))
end GlobalTheory.NormalApprox
