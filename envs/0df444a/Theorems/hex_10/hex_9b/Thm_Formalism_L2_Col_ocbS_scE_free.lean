-- Prove2me | Theorems.hex_10.hex_9b.Thm_Formalism_L2_Col_ocbS_scE_free
-- name    : Formalism.L2.Col.ocbS_scE_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:59.935569+00:00
-- url     : https://prove2.me/theorems/109ba11f-280d-5089-98ae-d59fed0d07ae
-- title:
--   Col: ocb S sc E free
-- statement:
--   The Col construction uses the ocb S sc E free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L254-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L254-L288

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.ocbS_scE_free {n' n c l s : ℕ} (hl : l < n + c) (hs : s < n' + (c + 1)) (hf : Loc.IsFree n' n c l s) :
    LocE.scE n' (fun i => i + 1) s - LocE.scE n (fun i => i + 1) l = (ocbD n' n l s : ℤ) ∧
      1 ≤ ocbD n' n l s ∧ ocbD n' n l s ≤ c + 1 := by sorry
