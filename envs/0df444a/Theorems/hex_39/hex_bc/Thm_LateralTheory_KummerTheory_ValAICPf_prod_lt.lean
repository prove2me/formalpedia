-- Prove2me | Theorems.hex_39.hex_bc.Thm_LateralTheory_KummerTheory_ValAICPf_prod_lt
-- name    : LateralTheory.KummerTheory.ValAICPf.prod_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:40.327063+00:00
-- url     : https://prove2.me/theorems/39bcacc7-d648-592d-8857-75bfa924dd8e
-- title:
--   Val AICPf: prod lt
-- statement:
--   The Val AICPf construction uses the prod lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L27-L37

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ValAICPf
variable {K : Type} [Field K] [IsAlgClosed K] (T : ValuationSubring K)

theorem LateralTheory.KummerTheory.ValAICPf.prod_lt (s : Multiset K) (hs : ∀ r ∈ s, T.valuation r ≤ 1) (h : T.valuation s.prod < 1) :
    ∃ r ∈ s, T.valuation r < 1 := by sorry
