-- Prove2me | Theorems.hex_37.hex_37.Thm_LateralTheory_E_t_E2Cut_IL_cancel
-- name    : LateralTheory.E.t_E2Cut.IL.cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:56.489477+00:00
-- url     : https://prove2.me/theorems/37374eed-bfc5-5511-a5a5-0e2dbfdbce72
-- title:
--   IL: cancel
-- statement:
--   The IL construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L135-L139

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.IL.cancel {W T S : Scheme.{0}} {c : W ⟶ T} {k : T ⟶ S} (hk : IsIntegralHom k) (h : IL (c ≫ k)) : IL c := by sorry
