-- Prove2me | Theorems.hex_2d.hex_0a.Thm_GlobalTheory_T_doubledLatticeHeight_selfDual_lattices_eq_conj
-- name    : GlobalTheory.T.doubledLatticeHeight_selfDual_lattices_eq_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:34:55.265056+00:00
-- url     : https://prove2.me/theorems/2d0a03a5-fc7b-5450-967c-85750818c1b5
-- title:
--   T: doubled Lattice Height self Dual lattices eq conj
-- statement:
--   The T construction uses the doubled Lattice Height self Dual lattices eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledLatticeHeightSelfDualLatticesEqConjStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledLatticeHeightSelfDualLatticesEqConjStatement.lean#L14-L15

import Mathlib
import Definitions.hex_ce.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConj
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_e0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConjStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubledLatticeHeight_selfDual_lattices_eq_conj : ∀ (D : D7) (A : HSp D) (L L' : Lat A), IsSelfDualC A L → IsSelfDualC A L' → ∃ k ∈ GfC A, ∀ (a : GL (Fin A.rank) (AE D)), IsMaj A a → ∀ g, hgtL A L' a g = hgtL A L a (k⁻¹ * g * k) := by sorry
