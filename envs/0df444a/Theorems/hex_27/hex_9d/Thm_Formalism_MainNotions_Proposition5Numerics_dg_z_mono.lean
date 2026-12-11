-- Prove2me | Theorems.hex_27.hex_9d.Thm_Formalism_MainNotions_Proposition5Numerics_dg_z_mono
-- name    : Formalism.MainNotions.Proposition5Numerics.dg_z_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:43:13.979973+00:00
-- url     : https://prove2.me/theorems/279d39f8-de7c-573a-a1f0-c5d7b2277e47
-- title:
--   Proposition5 Numerics: dg z mono
-- statement:
--   The Proposition5 Numerics construction uses the dg z mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L66-L69

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}

theorem Formalism.MainNotions.Proposition5Numerics.dg_z_mono (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) : StrictMono fun j : ℤ => Fr.fr j (r - 1) := by sorry
