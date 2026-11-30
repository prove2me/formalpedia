-- Prove2me | solution 1 for GlobalTheory.StrictHensUnion.DivIdx.el_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:07.166437+00:00
-- url     : https://prove2.me/submissions/5aa0045b-b960-4f7a-96c4-d5512596eb50

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion
namespace GlobalTheory.StrictHensUnion
namespace DivIdx
theorem _root_.solution {A : Type} [CommRing A] {M : Submonoid A} (x : DivIdx M) : x.el ∈ M :=
  (show M from x).2
end DivIdx
end GlobalTheory.StrictHensUnion
