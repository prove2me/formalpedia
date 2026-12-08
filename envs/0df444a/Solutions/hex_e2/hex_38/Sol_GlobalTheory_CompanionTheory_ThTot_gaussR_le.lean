-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.gaussR_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:27.707577+00:00
-- url     : https://prove2.me/submissions/3e19d3cc-289d-4831-8b7a-c50ae2b9c518

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartz
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTotalOfEuclidean
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.ThTot
theorem _root_.solution (l : D.what₂.Tau → ℝ) (L : ℝ) (hL0 : 0 < L) (hL : ∀ τ, L ≤ |l τ|)
    (z : D.what₂.Tau → Fin (V1 D).rank → Fin p → ℂ) :
    gaussR l z ≤ 1 * Real.exp (-(2 * Real.pi * L) * ‖z‖ ^ 2) := by
  rw [one_mul, gaussR]
  refine Real.exp_le_exp.2 ?_
  have hS : ∀ τ, 0 ≤ ∑ j, ∑ i, ‖z τ i j‖ ^ 2 := fun τ => by positivity
  have h1 : L * ∑ τ, ∑ j, ∑ i, ‖z τ i j‖ ^ 2 ≤ sqSum l z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right (hL τ) (hS τ)
  have h2 : ‖z‖ ^ 2 ≤ ∑ τ, ∑ j, ∑ i, ‖z τ i j‖ ^ 2 := by
    have h3 : ‖z‖ ≤ Real.sqrt (∑ τ, ∑ j, ∑ i, ‖z τ i j‖ ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun τ => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_
      calc ‖z τ i j‖ ^ 2 ≤ ∑ i, ‖z τ i j‖ ^ 2 :=
            Finset.single_le_sum (f := fun i => ‖z τ i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
        _ ≤ ∑ j, ∑ i, ‖z τ i j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ∑ i, ‖z τ i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun τ => ∑ j, ∑ i, ‖z τ i j‖ ^ 2) (fun τ _ => hS τ) (Finset.mem_univ τ)
    calc ‖z‖ ^ 2 ≤ Real.sqrt (∑ τ, ∑ j, ∑ i, ‖z τ i j‖ ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun τ _ => hS τ)
  have hp := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 hL0.le]
end GlobalTheory.CompanionTheory.ThTot
