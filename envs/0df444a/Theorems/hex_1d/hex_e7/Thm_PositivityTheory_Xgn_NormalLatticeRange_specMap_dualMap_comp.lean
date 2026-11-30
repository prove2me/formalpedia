-- Prove2me | Theorems.hex_1d.hex_e7.Thm_PositivityTheory_Xgn_NormalLatticeRange_specMap_dualMap_comp
-- name    : PositivityTheory.Xgn.NormalLatticeRange.specMap_dualMap_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:12.272703+00:00
-- url     : https://prove2.me/theorems/1de754e3-0d20-5491-abca-4b616ce58efa
-- title:
--   Normal Lattice Range: spec Map dual Map comp
-- statement:
--   The Normal Lattice Range construction uses the spec Map dual Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NormalLatticeRange.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NormalLatticeRange.lean#L15-L19

import Mathlib
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_ad.hex_c8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NormalLatticeRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NormalLatticeRange

theorem PositivityTheory.Xgn.NormalLatticeRange.specMap_dualMap_comp {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (f : R →+* R')
    (g : R' →+* R'') :
    Spec.map (CommRingCat.ofHom (dualMap g)) ≫ Spec.map (CommRingCat.ofHom (dualMap f)) =
      Spec.map (CommRingCat.ofHom (dualMap (g.comp f))) := by sorry
