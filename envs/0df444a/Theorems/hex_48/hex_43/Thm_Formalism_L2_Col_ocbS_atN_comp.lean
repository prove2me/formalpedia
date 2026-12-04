-- Prove2me | Theorems.hex_48.hex_43.Thm_Formalism_L2_Col_ocbS_atN_comp
-- name    : Formalism.L2.Col.ocbS_atN_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:08.880094+00:00
-- url     : https://prove2.me/theorems/4843d6bd-a86e-5c9a-9a49-ff50fdbd619c
-- title:
--   Col: ocb S at N comp
-- statement:
--   The Col construction uses the ocb S at N comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L232-L238

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.ocbS_atN_comp {a b d : ℕ} (g : (Fin b → k) →ₗ[k] (Fin d → k)) (y : (Fin a → k) →ₗ[k] (Fin b → k)) {l s : ℕ}
    (hl : l < d) (hs : s < a) :
    Loc.atN ((g ∘ₗ y) (Loc.eN k a s)) l = ∑ m : Fin b, Loc.atN (g (Loc.eN k b m.1)) l * Loc.atN (y (Loc.eN k a s)) m.1 := by sorry
