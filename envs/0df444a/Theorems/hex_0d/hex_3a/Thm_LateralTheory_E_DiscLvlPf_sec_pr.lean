-- Prove2me | Theorems.hex_0d.hex_3a.Thm_LateralTheory_E_DiscLvlPf_sec_pr
-- name    : LateralTheory.E.DiscLvlPf.sec_pr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:46.862931+00:00
-- url     : https://prove2.me/theorems/0d3ad167-3fb4-5715-a13f-8986e8da19bb
-- title:
--   Disc Lvl Pf: sec pr
-- statement:
--   The Disc Lvl Pf construction uses the sec pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L49-L51

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiscLvlPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.DiscLvlPf.sec_pr (P : PSh) : sec R P ≫ pr R P = 𝟙 _ := by sorry
