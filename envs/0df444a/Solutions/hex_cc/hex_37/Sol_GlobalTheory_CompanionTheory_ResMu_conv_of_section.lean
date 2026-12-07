-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ResMu.conv_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:59.703816+00:00
-- url     : https://prove2.me/submissions/07b7e08b-67fd-4be2-85f4-917d280b49f5

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
import Theorems.hex_49.hex_1a.Thm_GlobalTheory_CompanionTheory_ResMu_exists_bound
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_CompanionTheory_ResMu_eis_bound
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_CuspRep_exists_bound
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_SW_SiegelSum_exists_bound
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_WeilVacMove_exists_bound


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
namespace GlobalTheory.CompanionTheory.ResMu
theorem _root_.solution (hS : SphBound) (hp : 1 ≤ p) {H : G D p → ℝ≥0} (hH : IsHt H) {C : Set (G D p)} (hC : IsCompact C)
    (hcov : ∀ g, ∃ q ∈ P D p, ∃ c ∈ C, g = q * c) {σ : ℝ} (hσ : σ ∈ Ioc ((p : ℝ) / 2) (p / 2 + 1)) {s : G D p → ℂ}
    (hc : Continuous s) (hs : IsLaw 1 (σ : ℂ) s) (h : G D p) : CosetConv (P D p) (GF D p) s h := by
  obtain ⟨δ, hδ⟩ := exists_bound hH hC hcov hc hs
  obtain ⟨B, _, hB⟩ := eis_bound hS hp hH (isCompact_singleton (x := h))
  exact (hB σ hσ h (Set.mem_singleton h) s δ hδ).1
end GlobalTheory.CompanionTheory.ResMu
