-- Prove2me | Theorems.hex_26.hex_cc.Thm_LateralTheory_E_LevelIdentPf_cpull_iso_bij
-- name    : LateralTheory.E.LevelIdentPf.cpull_iso_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:57.374192+00:00
-- url     : https://prove2.me/theorems/26ccdc5c-6870-5d1c-a253-61cd4efbbcc0
-- title:
--   Level Ident Pf: cpull iso bij
-- statement:
--   The Level Ident Pf construction uses the cpull iso bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LevelIdentPf.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LevelIdentPf.lean#L35-L39

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_df.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LevelIdentPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LevelIdentPf.cpull_iso_bij {K L : Cx R} (e : HomotopyEquiv K L) (I : Cx R) (n : ℤ) :
    Function.Bijective (cpull e.hom I n) := by sorry
