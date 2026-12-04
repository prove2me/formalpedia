-- Prove2me | Theorems.hex_0c.hex_b3.Thm_P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f
-- name    : P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:48.714944+00:00
-- url     : https://prove2.me/theorems/0cb314a6-9ebf-59c0-b36c-a2f4eb0a94d7
-- title:
--   P2 M Formalism L2 Col ocb S at N to Lin  e12e146aa77f: P2 M Formalism L2 Col ocb S at N to Lin  e12e146aa77f
-- statement:
--   The P2 M Formalism L2 Col ocb S at N to Lin  e12e146aa77f construction uses the P2 M Formalism L2 Col ocb S at N to Lin  e12e146aa77f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L223-L226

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

theorem P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f {a b : ℕ} (M : Matrix (Fin b) (Fin a) k) {l s : ℕ} (hl : l < b) (hs : s < a) :
    Loc.atN (Matrix.toLin' M (Loc.eN k a s)) l = M ⟨l, hl⟩ ⟨s, hs⟩ := by sorry

alias «Formalism».«L2».«Col».«ocbS_atN_toLin'» := P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f
