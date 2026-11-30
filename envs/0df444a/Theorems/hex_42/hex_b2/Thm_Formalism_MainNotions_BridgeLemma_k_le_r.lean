-- Prove2me | Theorems.hex_42.hex_b2.Thm_Formalism_MainNotions_BridgeLemma_k_le_r
-- name    : Formalism.MainNotions.BridgeLemma.k_le_r
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:52.501743+00:00
-- url     : https://prove2.me/theorems/42b2ec9c-4fba-58ca-804c-131de0a3d288
-- title:
--   Bridge Lemma: k le r
-- statement:
--   The Bridge Lemma construction uses the k le r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ProductLValuesPolynomialBound.lean#L16-L21

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ}

theorem Formalism.MainNotions.BridgeLemma.k_le_r (D : D7) : (D.R.k : ℝ) ≤ D.R.r := by sorry
