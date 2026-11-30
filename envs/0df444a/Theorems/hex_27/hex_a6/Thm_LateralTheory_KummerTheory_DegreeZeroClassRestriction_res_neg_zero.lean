-- Prove2me | Theorems.hex_27.hex_a6.Thm_LateralTheory_KummerTheory_DegreeZeroClassRestriction_res_neg_zero
-- name    : LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_neg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:10.771985+00:00
-- url     : https://prove2.me/theorems/27a6ab1a-d477-52b5-8cbf-4fd880570ca1
-- title:
--   Degree Zero Class Restriction: res neg zero
-- statement:
--   The Degree Zero Class Restriction construction uses the res neg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ResNegZero.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ResNegZero.lean#L9-L13

import Definitions.hex_7e.hex_bd.Def_Development_EtaleCohomology_KummerTheory_EtaleKummerDegreeZeroCohomologyOfTwistSectionCla
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_a1.hex_46.Def_Development_EtaleCohomology_KummerTheory_ResNegZero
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DegreeZeroClassRestriction

theorem LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_neg_zero (R : Type) [CommRing R] (F : Shv R) (s : ℤ) (hs : s < 0) : IsZero ((res R F).X s) := by sorry
