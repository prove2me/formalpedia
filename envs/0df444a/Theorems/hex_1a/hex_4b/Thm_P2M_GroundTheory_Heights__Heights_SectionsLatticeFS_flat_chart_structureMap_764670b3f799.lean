-- Prove2me | Theorems.hex_1a.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.811248+00:00
-- url     : https://prove2.me/theorems/1a4b9a8c-fa96-566e-8027-b228209f8417
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS flat chart structure Map 764670b3f799: P2 M Ground Theory Heights  Heights Sections Lattice FS flat chart structure Map 764670b3f799
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS flat chart structure Map 764670b3f799 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS flat chart structure Map 764670b3f799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNFlat.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNFlat.lean#L27-L34

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory GroundTheory.Arith.SchemeCoh MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799 (A : Type u) [CommRing A] (N : ℕ) (j : Fin (N + 1)) :
    ((HomogeneousLocalization.fromZeroRingHom (ProjSpace.grading A N)
        (Submonoid.powers (X j : MvPolynomial (Fin (N + 1)) A))).comp
        (algebraMap A (ProjSpace.grading A N 0))).Flat := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«flat_chart_structureMap» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799
