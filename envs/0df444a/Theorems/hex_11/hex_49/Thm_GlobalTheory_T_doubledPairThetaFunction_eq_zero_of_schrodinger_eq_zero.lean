-- Prove2me | Theorems.hex_11.hex_49.Thm_GlobalTheory_T_doubledPairThetaFunction_eq_zero_of_schrodinger_eq_zero
-- name    : GlobalTheory.T.doubledPairThetaFunction_eq_zero_of_schrodinger_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:35:31.280566+00:00
-- url     : https://prove2.me/theorems/11492343-9ff5-5b9d-8081-addae804d12e
-- title:
--   T: doubled Pair Theta Function eq zero of schrodinger eq zero
-- statement:
--   The T construction uses the doubled Pair Theta Function eq zero of schrodinger eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledPairThetaFunctionEqZeroOfSchrodingerEqZerStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledPairThetaFunctionEqZeroOfSchrodingerEqZerStatement.lean#L15-L16

import Mathlib
import Definitions.hex_6e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairThetaFunctionEqZeroOfSchrodingerEqZer
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_e4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairThetaFunctionEqZeroOfSchrodingerEqZerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubledPairThetaFunction_eq_zero_of_schrodinger_eq_zero : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (A B : HSp D) (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ f, IsThetaFunO ψ (dblSp A) B f → sch ψ A B ν 𝓨 f = 0 → f = 0 := by sorry
