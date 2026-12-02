-- Prove2me | Theorems.hex_31.hex_41.Thm_LateralTheory_E_TruncPf_subsingleton_of_isZero
-- name    : LateralTheory.E.TruncPf.subsingleton_of_isZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:55.212873+00:00
-- url     : https://prove2.me/theorems/3141bf40-ad24-5d13-8c61-1bdd7a8202e8
-- title:
--   Trunc Pf: subsingleton of is Zero
-- statement:
--   The Trunc Pf construction uses the subsingleton of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L43-L47

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncPf
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.TruncPf.subsingleton_of_isZero {K : Cx R} (hK : IsZero K) (m : ℤ) : Subsingleton (HK R K F m) := by sorry
