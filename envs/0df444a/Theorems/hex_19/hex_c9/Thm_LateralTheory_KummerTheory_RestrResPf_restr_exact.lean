-- Prove2me | Theorems.hex_19.hex_c9.Thm_LateralTheory_KummerTheory_RestrResPf_restr_exact
-- name    : LateralTheory.KummerTheory.RestrResPf.restr_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:04.280221+00:00
-- url     : https://prove2.me/theorems/19c96c3f-6ab8-58c8-8c90-d18cf53054fd
-- title:
--   Restr Res Pf: restr exact
-- statement:
--   The Restr Res Pf construction uses the restr exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RestrResPf.lean#L12-L14

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_72.hex_e9.Def_Development_EtaleCohomology_KummerTheory_RestrResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RestrResPf

theorem LateralTheory.KummerTheory.RestrResPf.restr_exact (hex : LateralTheory.EtaleFoundations.EtaleSheafShortComplexExactIffLocallyLifts) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S)
    (C : ShortComplex (Shv S)) (h : C.Exact) : (C.map (restr φ)).Exact := by sorry
