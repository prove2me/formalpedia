-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.nomL_0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:49.112716+00:00
-- url     : https://prove2.me/submissions/668ead58-8e31-4cc6-812b-9c2cc5d804bd

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan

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
open B2
variable {N r K : ℕ} (R : Type) [CommRing R]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (i : Fin N) (m : Fin (r + K))
    (h : ¬ (condUS LL i m ↔ IsCostly mu c i)) : nomL R LL mu c i m = 0 := by
  unfold nomL; rw [if_neg h]
end Formalism.MainNotions.LemmaBAlt
