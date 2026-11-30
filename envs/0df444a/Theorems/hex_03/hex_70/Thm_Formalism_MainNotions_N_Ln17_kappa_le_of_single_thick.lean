-- Prove2me | Theorems.hex_03.hex_70.Thm_Formalism_MainNotions_N_Ln17_kappa_le_of_single_thick
-- name    : Formalism.MainNotions.N.Ln17.kappa_le_of_single_thick
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:32:13.945077+00:00
-- url     : https://prove2.me/theorems/0370aa6c-7e86-5d8d-9d32-249226298222
-- title:
--   Ln17: kappa le of single thick
-- statement:
--   The Ln17 construction uses the kappa le of single thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L298-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L298-L306

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17

theorem Formalism.MainNotions.N.Ln17.kappa_le_of_single_thick : ∀ {n : ℕ} [NeZero n] (l : ℕ) (hl : 11 ≤ l) (b w S η : ℕ) (up : ZMod n → Bool)
    (size : ZMod n → ℕ) (h20 : 20 * S ≤ b) (h20w : 20 * w ≤ b)
    (hnt : ∀ i, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i → size i ≤ w) (R : ℕ) (hR : 1 ≤ R) (hOne : One b η R up size)
    (hsz : ∀ i, η < size i) (c : ZMod n) (hc : c ∈ (arcOf b w S η up size).cuts)
    (hlen : (arcOf b w S η up size).len c ≤ R),
    (kapC l (arcOf b w S η up size) c : ℝ) ≤
      3 * (R : ℝ) ^ 2 * ((S : ℝ) + 1 + Real.logb l (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ))) := by sorry
