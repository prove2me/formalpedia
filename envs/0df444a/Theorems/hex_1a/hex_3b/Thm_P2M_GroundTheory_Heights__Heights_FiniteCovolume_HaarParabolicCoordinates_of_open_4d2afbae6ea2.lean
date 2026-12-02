-- Prove2me | Theorems.hex_1a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_of_open_4d2afbae6ea2
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_of_open_4d2afbae6ea2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T14:31:20.51664+00:00
-- url     : https://prove2.me/theorems/1a3b90e7-3342-5c62-9590-4e87a324793a
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Haar Parabolic Coordinates of open 4d2afbae6ea2: P2 M Ground Theory Heights  Heights Finite Covolume Haar Parabolic Coordinates of open 4d2afbae6ea2
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Haar Parabolic Coordinates of open 4d2afbae6ea2 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Haar Parabolic Coordinates of open 4d2afbae6ea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/OfUnfolding.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/OfUnfolding.lean#L126-L129

import Mathlib
import Definitions.hex_c1.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Assembly
import Definitions.hex_c3.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PReducedBasisBound
import Definitions.hex_35.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchCovolumeBound
import Definitions.hex_d7.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordEmbedBasis
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegralFormCovolume
import Definitions.hex_e8.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTraceHermNondegenerate
import Definitions.hex_eb.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualLatticeMultiple
import Definitions.hex_88.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordLatticeFullRank
import Definitions.hex_0d.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantTransport
import Definitions.hex_e3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementExtension
import Definitions.hex_e2.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineNormalForm
import Definitions.hex_1c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementLattice
import Definitions.hex_f7.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldAlongSubgroup
import Definitions.hex_93.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHaarParabolicCoordinates
import Definitions.hex_01.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerCovolume
import Definitions.hex_f1.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLatticePointsBelowFinite
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
import Definitions.hex_81.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDoubleCosetCovolume
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory IsDedekindDomain
open scoped Pointwise ComplexOrder ENNReal NumberField.AdeleRing
noncomputable section
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_of_open_4d2afbae6ea2 (h : HermitianForm F E W) (v : Basis ι E W)
    (hAU : ArchUnimodular.Statement h v) (hMS : MajorantStabCompact.Statement h v)
    (hLS : LineStabHaar.Statement h v) : HaarParabolicCoordinates.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HaarParabolicCoordinates».«of_open» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_of_open_4d2afbae6ea2
