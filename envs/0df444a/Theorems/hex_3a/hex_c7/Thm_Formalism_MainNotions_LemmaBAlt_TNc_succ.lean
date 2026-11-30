-- Prove2me | Theorems.hex_3a.hex_c7.Thm_Formalism_MainNotions_LemmaBAlt_TNc_succ
-- name    : Formalism.MainNotions.LemmaBAlt.TNc_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:53:36.202707+00:00
-- url     : https://prove2.me/theorems/3ac7ec96-bcaa-5065-8185-72227fbb4620
-- title:
--   Lemma BAlt: TNc succ
-- statement:
--   The Lemma BAlt construction uses the TNc succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L89-L103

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

theorem Formalism.MainNotions.LemmaBAlt.TNc_succ (mu : Fin (N + 1) → Fin (r + K) → ℤ) (hdom : ∀ i, Dominant (mu i)) (c : ℤ) (j : ℕ) (h : j < N) :
    TNc R mu c (j + 1) = colStep c (colH (mu ⟨j, by omega⟩) c - r) (colH (mu ⟨j + 1, by omega⟩) c - r)
      (fun b => X (⟨j, h⟩, Fin.natAdd r b)) (TNc R mu c j) := by sorry
