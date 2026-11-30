-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.integrand_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:41:02.928777+00:00
-- url     : https://prove2.me/submissions/083134fb-eb62-4fc2-a1f4-843ba1115c00

import Definitions.hex_34.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
import Definitions.hex_38.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_Integrand
import Theorems.hex_af.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ig_ae_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9c.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ig_psiGen_continuous
import Theorems.hex_c1.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ig_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hCW : ClosedW) (hCN : ClosedN) {z : Fin (2 * r + k + 1) → ℂ} (c : Fin r → ℂ)
    {π : Lap.Mat k r → (Vp →L[ℂ] Vp)} (hπ : Formalism.MainNotions.S.IsURepOn (UWset k r z) π)
    {μW μN : Measure (Mt k r)} (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) (hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN)
    {f : Lap.Mat k r → ℂ} (hf : ContinuousOn f (UH (Hpk k r))) (ξ : Vp) {x : Lap.Mat k r}
    (hx : x ∈ UH (Hpk k r)) :
    AEStronglyMeasurable (fun p : Mt k r × Mt k r => f (Matrix.of p.1 * Matrix.of p.2 * x) •
      Lap.chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by
  set S : Set (Mt k r × Mt k r) := {p | Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r} with hS
  have hc1 : Continuous fun p : Mt k r × Mt k r => (Matrix.of p.1 : Lap.Mat k r) := continuous_fst
  have hc2 : Continuous fun p : Mt k r × Mt k r => (Matrix.of p.2 : Lap.Mat k r) := continuous_snd
  have hSc : IsClosed S := ((hCW k r z).closed.preimage hc1).inter ((hCN k r).closed.preimage hc2)
  have hae : ∀ᵐ p ∂(μW.prod μN), p ∈ S := ig_ae_mem hW hN
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  apply ContinuousOn.aestronglyMeasurable _ hSc.measurableSet
  apply ContinuousOn.smul
  · refine hf.comp ((hc1.mul hc2).mul continuous_const).continuousOn ?_
    intro p hp
    exact ig_uh_mul (ig_uh_mul hp.1.1 hp.2.1) hx
  · unfold Lap.chiInv
    apply ContinuousOn.smul
    · exact (continuous_star.comp ((ig_psiGen_continuous k r z c).comp hc2)).continuousOn
    · have hinv : ContinuousOn (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Lap.Mat k r)⁻¹) S := by
        intro p hp
        apply ContinuousAt.continuousWithinAt
        refine (continuousAt_matrix_inv _ ?_).comp hc1.continuousAt
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((hCW k r z).unit _ hp.1).ne_zero
      exact (hπ.2.2 ξ).comp hinv (fun p hp => (hCW k r z).inv_mem _ hp.1)
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
