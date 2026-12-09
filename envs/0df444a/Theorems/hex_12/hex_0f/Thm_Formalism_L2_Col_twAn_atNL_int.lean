-- Prove2me | Theorems.hex_12.hex_0f.Thm_Formalism_L2_Col_twAn_atNL_int
-- name    : Formalism.L2.Col.twAn_atNL_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:20:19.083486+00:00
-- url     : https://prove2.me/theorems/120f6f08-aa2e-5f46-8b10-dacfc3be7318
-- title:
--   Col: tw An at NL int
-- statement:
--   The Col construction uses the tw An at NL int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L234-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L234-L239

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_atNL_int {N : ℕ} (k : ℕ) (s : Fin N) : IntAt P (atNL E N k (Pi.single s (1 : E))) := by sorry
