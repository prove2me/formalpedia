-- Prove2me | solution 1 for GlobalTheory.finrank_baseChange_eq_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:55.039672+00:00
-- url     : https://prove2.me/submissions/8d897471-a538-40bb-b768-8107a29e9cae

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
namespace GlobalTheory
theorem _root_.solution (P : Submodule R E) (k : Type*) [Field k] [Algebra R k]
    (h : Injective (P.subtype.lTensor k)) :
    finrank k (k ⊗[R] P) = finrank k (P.baseChange k) :=
  (LinearEquiv.ofInjective (P.subtype.baseChange k) h).finrank_eq
end GlobalTheory
