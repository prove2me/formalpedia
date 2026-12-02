-- Prove2me | Theorems.hex_24.hex_c3.Thm_Formalism_L2_Col_mti_span_map
-- name    : Formalism.L2.Col.mti_span_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:16:34.864802+00:00
-- url     : https://prove2.me/theorems/24c3d712-a122-5834-9415-18653d19ac9a
-- title:
--   Col: mti span map
-- statement:
--   The Col construction uses the mti span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L127-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L127-L145

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_span_map (lam : ι → DomWeight n) :
    Submodule.span K' (Set.range fun F : VV K lam => ((mtiMapVV s lam F : VV K' lam) : Pol K' ι n)) = VV K' lam := by sorry
