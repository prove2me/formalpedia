-- Prove2me | Theorems.hex_3d.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_SgW_map
-- name    : Formalism.MainNotions.LemmaBAlt.SgW_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:14:40.55158+00:00
-- url     : https://prove2.me/theorems/3d69daaa-5135-5595-9532-f9c3ad8e994a
-- title:
--   Lemma BAlt: Sg W map
-- statement:
--   The Lemma BAlt construction uses the Sg W map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnCongruence.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnCongruence.lean#L56-L72

import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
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

theorem Formalism.MainNotions.LemmaBAlt.SgW_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (LL : LiftLetters (Fin N))
    (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) :
    ∀ J, MvPolynomial.map φ (SgW R LL mu c j J) = SgW R' LL mu c j J := by sorry
