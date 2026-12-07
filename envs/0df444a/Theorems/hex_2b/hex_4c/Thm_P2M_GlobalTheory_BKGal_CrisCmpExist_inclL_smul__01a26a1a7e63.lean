-- Prove2me | Theorems.hex_2b.hex_4c.Thm_P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63
-- name    : P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:27.132489+00:00
-- url     : https://prove2.me/theorems/2b4c6db3-5786-5502-9898-e1797250f787
-- title:
--   P2 M Global Theory BKGal Cris Cmp Exist incl L smul  01a26a1a7e63: P2 M Global Theory BKGal Cris Cmp Exist incl L smul  01a26a1a7e63
-- statement:
--   The P2 M Global Theory BKGal Cris Cmp Exist incl L smul  01a26a1a7e63 construction uses the P2 M Global Theory BKGal Cris Cmp Exist incl L smul  01a26a1a7e63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisComparisonKisinLattice.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBcrisComparisonKisinLattice.lean#L34-L36

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisComparisonKisinLattice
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
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CrisCmpExist
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
  {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}

theorem P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63 (r : OA l O) (d : ι → OA l O) : inclL t ϖ P (r • d) = inclO l O r • inclL t ϖ P d := by sorry

alias «GlobalTheory».«BKGal».«CrisCmpExist».«inclL_smul'» := P2M_GlobalTheory_BKGal_CrisCmpExist_inclL_smul__01a26a1a7e63
