-- Prove2me | Theorems.hex_18.hex_5c.Thm_LateralTheory_KummerTheory_DerDictPf_DerDict_of
-- name    : LateralTheory.KummerTheory.DerDictPf.DerDict_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:56:10.988296+00:00
-- url     : https://prove2.me/theorems/185cbd9a-ad7d-5a89-af32-d8f49f9a1ce5
-- title:
--   Der Dict Pf: Der Dict of
-- statement:
--   The Der Dict Pf construction uses the Der Dict of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L75-L87

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_3c.Def_Development_EtaleCohomology_KummerTheory_DerDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DerDictPf

theorem LateralTheory.KummerTheory.DerDictPf.DerDict_of (hres : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties) : LateralTheory.KummerTheory.BockCut.DerDict := by sorry
