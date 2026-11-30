-- Prove2me | Theorems.hex_2f.hex_c8.Thm_LateralTheory_EWeil_ContinCut_evk_apply
-- name    : LateralTheory.EWeil.ContinCut.evk_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:37.015032+00:00
-- url     : https://prove2.me/theorems/2fc8d846-c113-54ba-a1aa-f89f7c3f70fc
-- title:
--   Contin Cut: evk apply
-- statement:
--   The Contin Cut construction uses the evk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/ContinCut.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/ContinCut.lean#L33-L33

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ContinCut
universe u v

theorem LateralTheory.EWeil.ContinCut.evk_apply (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) (k : ℕ) (x : Hl l E n i) : evk l E n i k x = x.1 k := by sorry
