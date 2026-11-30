-- Prove2me | Theorems.hex_02.hex_b4.Thm_Formalism_MainNotions_BridgeLemma_typed_factor_split
-- name    : Formalism.MainNotions.BridgeLemma.typed_factor_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:32.650236+00:00
-- url     : https://prove2.me/theorems/02b4eef5-5235-5594-8eeb-4746954bbfee
-- title:
--   Bridge Lemma: typed factor split
-- statement:
--   The Bridge Lemma construction uses the typed factor split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L196-L198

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

theorem Formalism.MainNotions.BridgeLemma.typed_factor_split (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) : HostFactorProductPowerIdentity D := by sorry
