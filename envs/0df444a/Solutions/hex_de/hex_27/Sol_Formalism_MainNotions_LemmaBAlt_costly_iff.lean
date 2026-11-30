-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.costly_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:27.942631+00:00
-- url     : https://prove2.me/submissions/5893ba03-f02f-41bd-a016-9b4321d44648

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (h : j < N) :
    IsCostly mu c ⟨j, h⟩ ↔
      (colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ r ≤ colH (mu ⟨j, by omega⟩) c) ∨
      (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ colH (mu ⟨j, by omega⟩) c ≤ r) := Iff.rfl
end Formalism.MainNotions.LemmaBAlt
