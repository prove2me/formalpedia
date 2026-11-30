-- Prove2me | Theorems.hex_28.hex_f3.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_lineUnit_res
-- name    : LateralTheory.EtaleFoundations.FirstChernUniqueness.lineUnit_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:10.069817+00:00
-- url     : https://prove2.me/theorems/28f3c5ca-e567-5d28-981d-0a5cee81dcdb
-- title:
--   First Chern Uniqueness: line Unit res
-- statement:
--   The First Chern Uniqueness construction uses the line Unit res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L38-L47

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FirstChernUniqueness

theorem LateralTheory.EtaleFoundations.FirstChernUniqueness.lineUnit_res {E : Spc} (L : E ⟶ ofCat (glCat 1)) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E 1 U) :
    lineUnit L (x.res g) = Units.map g.appTop.hom.toMonoidHom (lineUnit L x) := by sorry
