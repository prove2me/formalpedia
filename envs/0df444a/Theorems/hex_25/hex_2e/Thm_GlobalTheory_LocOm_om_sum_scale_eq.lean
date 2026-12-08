-- Prove2me | Theorems.hex_25.hex_2e.Thm_GlobalTheory_LocOm_om_sum_scale_eq
-- name    : GlobalTheory.LocOm.om_sum_scale_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:28:52.149485+00:00
-- url     : https://prove2.me/theorems/252e67d6-f324-5f60-9812-0eec8efea1fd
-- title:
--   Loc Om: om sum scale eq
-- statement:
--   The Loc Om construction uses the om sum scale eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L58-L80

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_31.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecompositionStatement
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexIntegralMatricesInSubstitutionImageStatement
import Definitions.hex_36.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilVacuumLocalModelIntegralMatrixPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open GlobalTheory GlobalTheory.LocOm
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke

theorem GlobalTheory.LocOm.om_sum_scale_eq : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (ω : Om S T), IsWeilDatumO ψ S T χS χT ω → ∀ (g : GA D S) (h : GA D T) (f : WO S T → ℂ), IsThetaFunO ψ S T f → f ≠ 0 → ∀ (c : ℂ), ‖c‖ = 1 → ∀ (r : ℝ), 0 < r → ∀ (R : Finset (WO S T)), (∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → ∃ (l : WO S T) (ε : ℂ), ‖ε‖ = 1 ∧ heisO ψ S T l f = ε • f ∧ ψ (symplO S T (u - u') l) ≠ 1) → ω (g, h) f = ((r : ℂ) * c) • ∑ u ∈ R, heisO ψ S T u f → r = (Real.sqrt (R.card : ℝ))⁻¹ := by sorry
