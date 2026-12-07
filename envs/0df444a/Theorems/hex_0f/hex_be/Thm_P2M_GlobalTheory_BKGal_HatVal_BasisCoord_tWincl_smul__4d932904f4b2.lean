-- Prove2me | Theorems.hex_0f.hex_be.Thm_P2M_GlobalTheory_BKGal_HatVal_BasisCoord_tWincl_smul__4d932904f4b2
-- name    : P2M_GlobalTheory_BKGal_HatVal_BasisCoord_tWincl_smul__4d932904f4b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:07.533813+00:00
-- url     : https://prove2.me/theorems/0fbeccd6-98de-5394-8f7d-4b67bf423b96
-- title:
--   P2 M Global Theory BKGal Hat Val Basis Coord t Wincl smul  4d932904f4b2: P2 M Global Theory BKGal Hat Val Basis Coord t Wincl smul  4d932904f4b2
-- statement:
--   The P2 M Global Theory BKGal Hat Val Basis Coord t Wincl smul  4d932904f4b2 construction uses the P2 M Global Theory BKGal Hat Val Basis Coord t Wincl smul  4d932904f4b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoordEPowBasis.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoordEPowBasis.lean#L22-L29

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEPowBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BKGal.HatVal
open scoped GlobalTheory.BKGal.HatVal
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.HatVal GlobalTheory.BKGal.HatVal.BasisCoord
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [NormedAlgebra ℚ_[l] K] [Algebra O K]
  {G : Type} [Group G] [TopologicalSpace G]

theorem P2M_GlobalTheory_BKGal_HatVal_BasisCoord_tWincl_smul__4d932904f4b2 {R R' : Type} [CommRing R] [CommRing R'] [Algebra O R] [Algebra O R'] (f : R →ₐ[O] R')
    (T : LocLat G ℚ_[l] K O) (r : R) (z : TW R T) : TWincl f T (r • z) = f r • TWincl f T z := by sorry

alias «GlobalTheory».«BKGal».«HatVal».«BasisCoord».«tWincl_smul'» := P2M_GlobalTheory_BKGal_HatVal_BasisCoord_tWincl_smul__4d932904f4b2
