-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.mem_topNil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:06.477901+00:00
-- url     : https://prove2.me/submissions/22a1a226-7f2d-4364-9d6e-aa55547f448e

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M]
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution {I : Ideal R} {T : κ → Module.End R M} {m : M} :
    m ∈ topNil I T ↔ ∀ i (j : ℕ), ∀ᶠ r : ℕ in atTop, (T i ^ r) m ∈ (I ^ j • ⊤ : Submodule R M) := Iff.rfl
end UpperTheory.V.AlgebraTools
