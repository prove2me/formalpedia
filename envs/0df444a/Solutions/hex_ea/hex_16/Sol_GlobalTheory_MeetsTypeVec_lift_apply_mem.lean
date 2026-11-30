-- Prove2me | solution 1 for GlobalTheory.MeetsTypeVec.lift_apply_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:26.366862+00:00
-- url     : https://prove2.me/submissions/fd158157-06c0-43f6-a91f-7b6b5d863c11

import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_25.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen
noncomputable section
open GlobalTheory GlobalTheory.MeetsTypeVec
namespace GlobalTheory.MeetsTypeVec
theorem _root_.solution {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (φ : G →* Module.End K V) (W : Submodule K V) (hW : ∀ g x, x ∈ W → φ g x ∈ W)
    (a : MonoidAlgebra K G) {x : V} (hx : x ∈ W) :
    MonoidAlgebra.lift K (Module.End K V) G φ a x ∈ W := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun g _ => by
    rw [LinearMap.smul_apply]; exact W.smul_mem _ (hW g x hx)
end GlobalTheory.MeetsTypeVec
