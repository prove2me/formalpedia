-- Prove2me | Theorems.hex_10.hex_91.Thm_Formalism_MainNotions_G_GramWindowAlt_cW_sum
-- name    : Formalism.MainNotions.G.GramWindowAlt.cW_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:49.219184+00:00
-- url     : https://prove2.me/theorems/10918913-871c-538e-b745-21fb1eb40f82
-- title:
--   Gram Window Alt: c W sum
-- statement:
--   The Gram Window Alt construction uses the c W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/PhiPair.lean#L53-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/PhiPair.lean#L53-L74

import Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
import Definitions.hex_13.hex_07.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_TieFPowMulFree
import Definitions.hex_2b.hex_96.Def_Formalism_PolynomialDimension_ChangeLatticeGoodRank
import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM

theorem Formalism.MainNotions.G.GramWindowAlt.cW_sum {K : Type} [Field K] (q J z : ℕ) (hq : J ≤ q) (mm : ℕ → K) :
    ∑ i ∈ range (J + 1), cW q J mm i * (z.choose i : K) =
      ∑ l ∈ range (J + 1), (-1 : K) ^ l * ((q + z - l).choose (J - l) : K) * mm l := by sorry
