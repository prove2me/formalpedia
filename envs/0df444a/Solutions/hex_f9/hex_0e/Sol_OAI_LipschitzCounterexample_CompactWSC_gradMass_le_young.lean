-- Prove2me | solution 1 for OAI.LipschitzCounterexample.CompactWSC.gradMass_le_young
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:10:25.311344+00:00
-- url     : https://prove2.me/submissions/a04b2d9c-9db5-4f1e-8164-78207adf6a2f

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks
import Definitions.hex_a8.hex_a9.Def_OAI_Analysis_LipschitzEquivalence_SmoothHilbert
import Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
import Definitions.hex_55.hex_09.Def_OAI_Analysis_LipschitzEquivalence_FiniteRows
import Definitions.hex_84.hex_6e.Def_OAI_Analysis_LipschitzEquivalence_SmoothCalculus
import Definitions.hex_61.hex_5f.Def_OAI_Analysis_LipschitzEquivalence_EnergyEstimates

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.CompactWSC
universe uH
open scoped ContDiff BigOperators NNReal Topology
open Set Filter MeasureTheory FreeSpace
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem h50c_grad_norm (f : Smooth H) (x : H) : ‖Smooth.grad x f‖ = ‖fderiv ℝ (f : H → ℝ) x‖ := by
  change ‖(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (f : H → ℝ) x)‖ = _
  exact LinearIsometryEquiv.norm_map _ _

theorem h50c_grad_le_one (f : Smooth H) (hf : LipschitzWith 1 (f : H → ℝ)) (x : H) :
    ‖Smooth.grad x f‖ ≤ 1 := by
  rw [h50c_grad_norm]
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf

theorem h50c_grad_cont (f : Smooth H) (p q : H) :
    Continuous (fun t : ℝ => Smooth.grad (edge p q t) f) := by
  change Continuous (fun t : ℝ => (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (f : H → ℝ) (edge p q t)))
  have he : Continuous (fun t : ℝ => edge p q t) := by
    unfold edge; exact continuous_const.add (continuous_id.smul continuous_const)
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    ((f.contDiff.continuous_fderiv (by simp)).comp he)

theorem solution (a : MolecularData H) (f : Smooth H) {t : ℝ} (ht : 0 < t) :
    gradMass a f ≤ t*a.cost+(4*t)⁻¹*gradEnergy a f := by
  unfold gradMass gradEnergy MolecularData.cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  set w := |a.coeff i| * dist (a.p i) (a.q i) with hw
  have hw0 : 0 ≤ w := by positivity
  set g : ℝ → H := fun s => Smooth.grad (edge (a.p i) (a.q i) s) f with hg
  have hc : Continuous g := h50c_grad_cont f _ _
  have hc1 : Continuous (fun s => ‖g s‖) := hc.norm
  have hc2 : Continuous (fun s => ‖g s‖ ^ 2) := hc.norm.pow 2
  have hpt : ∀ s, ‖g s‖ ≤ t + (4 * t)⁻¹ * ‖g s‖ ^ 2 := by
    intro s
    have h1 : 0 ≤ (‖g s‖ - 2 * t) ^ 2 := sq_nonneg _
    rw [← sub_nonneg]
    have : t + (4 * t)⁻¹ * ‖g s‖ ^ 2 - ‖g s‖ = (4 * t)⁻¹ * (‖g s‖ - 2 * t) ^ 2 := by
      field_simp; ring
    rw [this]; positivity
  have hc3 : Continuous (fun s => t + (4 * t)⁻¹ * ‖g s‖ ^ 2) := continuous_const.add (continuous_const.mul hc2)
  have hmono : ∫ s in (0:ℝ)..1, ‖g s‖ ≤ ∫ s in (0:ℝ)..1, (t + (4 * t)⁻¹ * ‖g s‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)
      (fun s _ => hpt s)
  have hc4 : Continuous (fun s => (4 * t)⁻¹ * ‖g s‖ ^ 2) := continuous_const.mul hc2
  have e : ∫ s in (0:ℝ)..1, (t + (4 * t)⁻¹ * ‖g s‖ ^ 2) = t + (4 * t)⁻¹ * ∫ s in (0:ℝ)..1, ‖g s‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hc4.intervalIntegrable 0 1), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp
  have hint : ∫ s in (0:ℝ)..1, ‖g s‖ ≤ t + (4 * t)⁻¹ * ∫ s in (0:ℝ)..1, ‖g s‖ ^ 2 := e ▸ hmono
  calc w * ∫ s in (0:ℝ)..1, ‖g s‖ ≤ w * (t + (4 * t)⁻¹ * ∫ s in (0:ℝ)..1, ‖g s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint hw0
    _ = _ := by ring

