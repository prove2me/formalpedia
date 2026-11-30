-- Prove2me | Theorems.hex_0a.hex_24.Thm_Formalism_MainNotions_BridgeLemma_finprod_typedPl
-- name    : Formalism.MainNotions.BridgeLemma.finprod_typedPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:53:43.185275+00:00
-- url     : https://prove2.me/theorems/0a241183-31be-49a2-b562-b65b20b0171e
-- title:
--   Bridge Lemma: finprod typed Pl
-- statement:
--   The Bridge Lemma construction uses the finprod typed Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L180-L187

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.finprod_typedPl (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) (φ : ℝ → ℝ) :
    ∏ᶠ p ∈ typedPl D, φ (Ideal.absNorm p.asIdeal : ℝ) =
      φ (D.host.g 0 : ℝ) ^ D.R.f * φ (D.host.g 1 : ℝ) ^ D.R.f := by sorry
