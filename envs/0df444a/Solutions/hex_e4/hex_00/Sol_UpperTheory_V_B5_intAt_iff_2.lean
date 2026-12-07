-- Prove2me | solution 2 for UpperTheory.V.B5.intAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:16.898492+00:00
-- url     : https://prove2.me/submissions/6d70621a-25b6-4934-bc78-176cc89157ec

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
theorem solution {Γ : Type} [CommGroup Γ] (l : ℕ) [Fact l.Prime] (t : ℕ) (z : MonoidAlgebra ℚ Γ) :
    IntAt l t z ↔ ∀ g, InPow l t (z.coeff g) := by 
  first | exact Iff.rfl | rfl | simp
