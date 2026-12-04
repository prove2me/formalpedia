-- Prove2me | Theorems.hex_19.hex_cb.Thm_P2M_Formalism_L2_Col_redP_natCast__dec848c170dd
-- name    : P2M_Formalism_L2_Col_redP_natCast__dec848c170dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:42.277796+00:00
-- url     : https://prove2.me/theorems/19cb241a-eb42-5c88-8043-c7116403665f
-- title:
--   P2 M Formalism L2 Col red P nat Cast  dec848c170dd: P2 M Formalism L2 Col red P nat Cast  dec848c170dd
-- statement:
--   The P2 M Formalism L2 Col red P nat Cast  dec848c170dd construction uses the P2 M Formalism L2 Col red P nat Cast  dec848c170dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L55-L57

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_Formalism_L2_Col_redP_natCast__dec848c170dd (i : ℕ) : redP P (i : E) = ((i : ℕ) : 𝓞 E ⧸ P.asIdeal) := by sorry

alias «Formalism».«L2».«Col».«redP_natCast₂» := P2M_Formalism_L2_Col_redP_natCast__dec848c170dd
