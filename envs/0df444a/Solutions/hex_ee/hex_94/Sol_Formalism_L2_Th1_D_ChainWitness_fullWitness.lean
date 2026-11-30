-- Prove2me | solution 1 for Formalism.L2.Th1.D.ChainWitness.fullWitness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:55:20.581974+00:00
-- url     : https://prove2.me/submissions/dcdc310d-d840-4ab1-867c-92819c8b8a43

import Definitions.hex_aa.hex_ab.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementN
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_79.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NonVac
import Theorems.hex_00.hex_6d.Thm_Formalism_L2_Th1_D_ChainWitness_fieldWitness
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D Formalism.L2.Th1.D.ChainWitness
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (Integral Unram)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog Simeq Gser BetaHyp)
namespace Formalism.L2.Th1.D.ChainWitness
theorem _root_.solution (hF : KurFrob) (hR : KurRoots) (hC : KurComplete) (hT : TrDualExists)
    (hB : FOfBetaHyp) (l : ℕ) [Fact l.Prime] (hl : 2 < l) (ν r0 r1 : ℕ) [NeZero ν] :
    ∃ (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (F be : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) (om oms : Fin ν → MaximalUnramifiedExtension l)
      (U0 Φ : MvPowerSeries (Bool × Fin ν × Fin r0 × Fin r1) ℂ_[l]) (ph : PowerSeries (MaximalUnramifiedExtension l)),
      UnrOK (MaximalUnramifiedExtension l) l σ ∧ CompleteSpace (MaximalUnramifiedExtension l) ∧ (∀ a, ‖(MaximalUnramifiedExtension l).subtype a‖ = ‖a‖) ∧
      (∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ 2 - 1)) ∧
      (∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ (2 * ν) - 1)) ∧ 2 ≤ 2 * ν ∧ Even (2 * ν) ∧
      (∃ ϖ : ℂ_[l], ϖ ^ (l ^ 2 - 1) = (l : ℂ_[l])) ∧
      OwOK (2 * ν) σ om oms ∧ TrDual (2 * ν) σ om oms ∧ IsLawOfLog l F ∧ F1 F be ∧ F2 l σ be ∧
      ¬ Simeq be 0 ∧ Integral U0 ∧ MvPowerSeries.constantCoeff Φ = 0 ∧
      Simeq Φ (sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be)) ∧
      Simeq (MvPowerSeries.C (2 : MaximalUnramifiedExtension l) * ph)
        (MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries (MaximalUnramifiedExtension l))) be) := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, ⟨om, oms, h9, h10⟩, F, h11, be, h12, h13, h14⟩ :=
    fieldWitness hF hR hC hT hB l hl ν
  have hbe0 : MvPowerSeries.constantCoeff be = 0 := by
    have := h12.1 0 (Or.inl rfl)
    simpa using this
  refine ⟨σ, F, be, om, oms, 1, sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be),
    PowerSeries.C ((2 : MaximalUnramifiedExtension l)⁻¹) *
      MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries (MaximalUnramifiedExtension l))) be,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [MvPowerSeries.coeff_one]
    split_ifs <;> simp
  · unfold sumE
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e _
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro i; simp)) (by intro i; simp)
      (by rw [MvPowerSeries.constantCoeff_map, hbe0, map_zero])
  · exact (Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[l] _).1 _
  · have : MvPowerSeries.C (2 : MaximalUnramifiedExtension l) * (PowerSeries.C ((2 : MaximalUnramifiedExtension l)⁻¹) *
        MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries (MaximalUnramifiedExtension l))) be) =
        MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries (MaximalUnramifiedExtension l))) be := by
      rw [← mul_assoc]
      have h2 : (MvPowerSeries.C (2 : MaximalUnramifiedExtension l) : MvPowerSeries Unit (MaximalUnramifiedExtension l)) *
          PowerSeries.C ((2 : MaximalUnramifiedExtension l)⁻¹) = 1 := by
        change (MvPowerSeries.C (2 : MaximalUnramifiedExtension l) : MvPowerSeries Unit (MaximalUnramifiedExtension l)) *
          MvPowerSeries.C ((2 : MaximalUnramifiedExtension l)⁻¹) = 1
        rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
      rw [h2, one_mul]
    rw [this]
    exact (Formalism.InvariantFactorPaths.G7.Top.simeqRules (MaximalUnramifiedExtension l) _).1 _
end Formalism.L2.Th1.D.ChainWitness
