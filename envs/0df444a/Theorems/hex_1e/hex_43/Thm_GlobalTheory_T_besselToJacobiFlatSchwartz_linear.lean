-- Prove2me | Theorems.hex_1e.hex_43.Thm_GlobalTheory_T_besselToJacobiFlatSchwartz_linear
-- name    : GlobalTheory.T.besselToJacobiFlatSchwartz_linear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:25:49.626205+00:00
-- url     : https://prove2.me/theorems/1e432cac-e591-5f6e-950e-28a1946c0b14
-- title:
--   T: bessel To Jacobi Flat Schwartz linear
-- statement:
--   The T construction uses the bessel To Jacobi Flat Schwartz linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselToJacobiFlatSchwartzLinearStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselToJacobiFlatSchwartzLinearStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzLinear
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselToJacobiFlatSchwartz_linear : ∀ (D : D7), FlatLaw D → ∀ (ψ : AddChar (AF D.host.F) ℂ) (ρ : ℕ) (B : BesLev D ρ) (J : JacLev D ρ) (st : StepBF ψ B J) (f g : WO B.V J.W → ℂ) (a : ℂ), IsThetaFunO ψ B.V J.W f → IsThetaFunO ψ B.V J.W g → flatBF st (f + g) = flatBF st f + flatBF st g ∧ flatBF st (a • f) = a • flatBF st f := by sorry
