-- Prove2me | Theorems.hex_3b.hex_3f.Thm_Formalism_HN_inner_eq_sum_pl
-- name    : Formalism.HN.inner_eq_sum_pl
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:29:15.682889+00:00
-- url     : https://prove2.me/theorems/3b3f0395-dd7b-411f-86b1-d9f7a59adf26
-- title:
--   HN: inner eq sum pl
-- statement:
--   The HN construction uses the inner eq sum pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/RescaleCovol.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/RescaleCovol.lean#L29-L34

import Definitions.hex_60.hex_4a.Def_Formalism_HarderNarasimhan_DefsPl
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
import Definitions.hex_2c.hex_7d.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_GramBlock
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_02.hex_5f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RescaleCovol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.HN

theorem Formalism.HN.inner_eq_sum_pl {P ι : Type*} [Fintype P] [Fintype ι]
    (x y : EuclideanSpace ℝ (P × ι × Fin 2)) :
    inner ℝ x y = ∑ p, x p * y p := by sorry
