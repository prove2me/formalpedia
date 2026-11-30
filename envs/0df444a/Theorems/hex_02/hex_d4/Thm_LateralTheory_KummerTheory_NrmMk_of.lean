-- Prove2me | Theorems.hex_02.hex_d4.Thm_LateralTheory_KummerTheory_NrmMk_of
-- name    : LateralTheory.KummerTheory.NrmMk_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:41.663462+00:00
-- url     : https://prove2.me/theorems/02d47dd7-222d-5853-adda-7d7a8cffcc2e
-- title:
--   Kummer Theory: Nrm Mk of
-- statement:
--   The Kummer Theory construction uses the Nrm Mk of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NrmMkPf.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NrmMkPf.lean#L48-L60

import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Definitions.hex_d1.hex_f8.Def_Development_EtaleCohomology_KummerTheory_NrmMkPf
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
open LateralTheory LateralTheory.KummerTheory
open NrmMkPf

theorem LateralTheory.KummerTheory.NrmMk_of : NrmMk := by sorry
