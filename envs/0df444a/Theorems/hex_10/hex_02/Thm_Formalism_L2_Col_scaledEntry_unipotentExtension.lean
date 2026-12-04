-- Prove2me | Theorems.hex_10.hex_02.Thm_Formalism_L2_Col_scaledEntry_unipotentExtension
-- name    : Formalism.L2.Col.scaledEntry_unipotentExtension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:39.38512+00:00
-- url     : https://prove2.me/theorems/10027a02-1eef-5ea6-b456-e040fb9183ba
-- title:
--   Col: scaled Entry unipotent Extension
-- statement:
--   The Col construction uses the scaled Entry unipotent Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L294-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L294-L318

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.scaledEntry_unipotentExtension {n' n c q : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' (c + 1) n c → E) {l s : ℕ}
    (hl : l < n + c) (hs : s < n' + (c + 1)) :
    ocbBEnt n' n q (Loc.xx1 xj t) l s =
      if hf : Loc.IsFree n' n c l s then t ⟨(⟨l, hl⟩, ⟨s, hs⟩), hf⟩ * (q : E) ^ ocbD n' n l s
      else if s < n' then (if l < n then Loc.atN (xj (Loc.eN E n' s)) l else 0)
      else if l = n + (s - n') then 1 else 0 := by sorry
