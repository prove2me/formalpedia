-- Prove2me | Theorems.hex_3e.hex_db.Thm_GlobalTheory_CompanionTheory_ResMu_law_bound
-- name    : GlobalTheory.CompanionTheory.ResMu.law_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:59:29.657558+00:00
-- url     : https://prove2.me/theorems/3edbad3c-9e74-5fd3-acae-80172121e557
-- title:
--   Res Mu: law bound
-- statement:
--   The Res Mu construction uses the law bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L69-L83

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.ResMu.law_bound {H : G D p → ℝ≥0} (hH : IsHt H) {C : Set (G D p)} (hcov : ∀ g, ∃ q ∈ P D p, ∃ c ∈ C, g = q * c) {σ : ℝ}
    {s : G D p → ℂ} (hs : IsLaw 1 (σ : ℂ) s) {δ : ℝ} (hδ : ∀ c ∈ C, ‖s c‖ ≤ δ * (H c : ℝ) ^ (σ + p / 2)) (g : G D p) :
    ‖s g‖ ≤ δ * (H g : ℝ) ^ (σ + p / 2) := by sorry
