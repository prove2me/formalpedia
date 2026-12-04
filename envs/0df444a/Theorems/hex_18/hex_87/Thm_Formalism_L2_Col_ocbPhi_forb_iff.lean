-- Prove2me | Theorems.hex_18.hex_87.Thm_Formalism_L2_Col_ocbPhi_forb_iff
-- name    : Formalism.L2.Col.ocbPhi_forb_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:42:43.360194+00:00
-- url     : https://prove2.me/theorems/188799cc-8649-5b64-8959-2591343e3b0c
-- title:
--   Col: ocb Phi forb iff
-- statement:
--   The Col construction uses the ocb Phi forb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L11-L18

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem Formalism.L2.Col.ocbPhi_forb_iff {k₀ m t a p p' : ℕ} (hk : 1 ≤ k₀) (hm : 4 ≤ m) (hra : k₀ + m - 1 ≤ a) (hne : p ≠ p') (hp' : p' < a) :
    (a ≤ p ∨ (p' < k₀ + m - 1 ∧ p < a ∧ (k₀ + m - 1 ≤ p ∨ symIdx k₀ (m / 2 - 1) p' < symIdx k₀ (m / 2 - 1) p ∨
        (p' = k₀ + (m / 2 - 1) ∧ p < k₀))) ∨
      (k₀ + m - 1 ≤ p' ∧ p < a ∧ (p' - (k₀ + m - 1)) / t < (p - (k₀ + m - 1)) / t)) ↔ ¬ ocbAllow k₀ m t a p p' := by sorry
