-- Prove2me | Theorems.hex_46.hex_d7.Thm_GlobalTheory_WeilLevel_openKer
-- name    : GlobalTheory.WeilLevel.openKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:40.827009+00:00
-- url     : https://prove2.me/theorems/46d7eaf2-c6f0-5f18-9def-9a4dcf3fdbcd
-- title:
--   Weil Level: open Ker
-- statement:
--   The Weil Level construction uses the open Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaFunctionOpenStabilizer.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaFunctionOpenStabilizer.lean#L19-L19

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeLevelOpenStabilizerUnitaryStatement
import Definitions.hex_cb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionProdConjEqOfHeisenbergFixedStatement
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenEqOneOfContinuousMulFinitePointsStatement
import Definitions.hex_e5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionOpenStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilLevel

theorem GlobalTheory.WeilLevel.openKer : ∀ {D : D7} (T : HSp D) (K : Subgroup (GA D T)), IsOpen (K : Set (GA D T)) → ∀ F : GA D T → ℂ, Continuous F → F 1 = 1 → (∀ a ∈ K, a ∈ GfC T → ∀ b ∈ K, b ∈ GfC T → F (a * b) = F a * F b) → ∃ U : Subgroup (GA D T), IsOpen (U : Set (GA D T)) ∧ ∀ k ∈ U, k ∈ GfC T → F k = 1 := by sorry
