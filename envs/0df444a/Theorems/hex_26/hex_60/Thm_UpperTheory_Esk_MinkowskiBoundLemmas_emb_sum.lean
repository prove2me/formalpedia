-- Prove2me | Theorems.hex_26.hex_60.Thm_UpperTheory_Esk_MinkowskiBoundLemmas_emb_sum
-- name    : UpperTheory.Esk.MinkowskiBoundLemmas.emb_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:18:44.870501+00:00
-- url     : https://prove2.me/theorems/266048bd-27cd-521d-ab3d-63be72a18bcd
-- title:
--   Minkowski Bound Lemmas: emb sum
-- statement:
--   The Minkowski Bound Lemmas construction uses the emb sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMinkP.lean#L106-L109

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP
import Theorems.hex_92.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_FD_PerpComponentCombination_emb_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical

theorem UpperTheory.Esk.MinkowskiBoundLemmas.emb_sum (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (u : Ix F → ℤ) (w : Rp F) :
    InfinitePlace.embedding_of_isReal w.2 (∑ i, (u i : F) * integralBasis F i)
      = B F (fun i => (u i : ℝ)) w := by sorry
