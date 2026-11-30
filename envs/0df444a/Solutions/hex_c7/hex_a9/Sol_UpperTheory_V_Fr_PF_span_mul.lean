-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:16.082777+00:00
-- url     : https://prove2.me/submissions/f2b45a4b-16e6-493a-8d4e-4ddcf0e2363d

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
namespace UpperTheory.V.Fr.PF
theorem _root_.solution {G C A : Type} [Monoid G] [CommRing C] [Ring A] [Algebra C A] (r : G →* A) {a b : A}
    (ha : a ∈ Submodule.span C (Set.range r)) (hb : b ∈ Submodule.span C (Set.range r)) :
    a * b ∈ Submodule.span C (Set.range r) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  exact ⟨g * h, map_mul r g h⟩
end UpperTheory.V.Fr.PF
