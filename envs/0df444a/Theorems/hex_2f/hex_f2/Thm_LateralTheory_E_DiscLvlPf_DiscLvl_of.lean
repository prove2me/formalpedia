-- Prove2me | Theorems.hex_2f.hex_f2.Thm_LateralTheory_E_DiscLvlPf_DiscLvl_of
-- name    : LateralTheory.E.DiscLvlPf.DiscLvl_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:54:48.797737+00:00
-- url     : https://prove2.me/theorems/2ff2d247-5c6f-5548-b3e9-8dae87b5bc63
-- title:
--   Disc Lvl Pf: Disc Lvl of
-- statement:
--   The Disc Lvl Pf construction uses the Disc Lvl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L85-L99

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
open LateralTheory.E.DiscLvlPf

theorem LateralTheory.E.DiscLvlPf.DiscLvl_of : LateralTheory.E.CechFiltPf.DiscLvl := by sorry
