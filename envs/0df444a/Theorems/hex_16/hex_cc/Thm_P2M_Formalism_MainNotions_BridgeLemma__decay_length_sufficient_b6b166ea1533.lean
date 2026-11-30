-- Prove2me | Theorems.hex_16.hex_cc.Thm_P2M_Formalism_MainNotions_BridgeLemma__decay_length_sufficient_b6b166ea1533
-- name    : P2M_Formalism_MainNotions_BridgeLemma__decay_length_sufficient_b6b166ea1533
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:26:01.952997+00:00
-- url     : https://prove2.me/theorems/16cc28e5-0c68-5b08-9220-4dfabee33072
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  decay length sufficient b6b166ea1533: P2 M Formalism Main Notions Bridge Lemma  decay length sufficient b6b166ea1533
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  decay length sufficient b6b166ea1533 construction uses the P2 M Formalism Main Notions Bridge Lemma  decay length sufficient b6b166ea1533 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneF.lean#L12-L37

import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__decay_length_sufficient_b6b166ea1533 {m k r c B : ℝ} (hm : m = 2 * r + 2) (hr : 0 ≤ r) (hk : m + 3 ≤ k) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (ha : B * m ^ 5 ≤ k) :
    (r + 1) * (12 * (c * r ^ 2) + B * m ^ 2 / 2 + B * m ^ 4 + 12 * (r + 1) ^ 2) + 1 ≤ (9 * c + 3) * k * m ^ 2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«decay_length_sufficient» := P2M_Formalism_MainNotions_BridgeLemma__decay_length_sufficient_b6b166ea1533
