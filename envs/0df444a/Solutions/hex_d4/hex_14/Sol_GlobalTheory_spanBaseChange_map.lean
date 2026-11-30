-- Prove2me | solution 1 for GlobalTheory.spanBaseChange_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:04.277386+00:00
-- url     : https://prove2.me/submissions/8d17d610-c94c-423f-b2bf-84867a946975

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (K S L : Type*) [CommRing R] [Field K] [CommRing S] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra S L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
omit [Algebra R K] [IsScalarTower R K V] [IsScalarTower R K V'] [Algebra R S] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R S L]
namespace GlobalTheory
theorem _root_.solution [LinearMap.CompatibleSMul V V' R K] (f : V →ₗ[K] V')
    (M : Submodule R V) :
    spanBaseChange K S L (M.map (f.restrictScalars R)) =
      (spanBaseChange K S L M).map ((f.baseChange L).restrictScalars S) := by
  simp only [spanBaseChange, Submodule.map_span, Submodule.map_coe, Set.image_image]
  rfl
end GlobalTheory
