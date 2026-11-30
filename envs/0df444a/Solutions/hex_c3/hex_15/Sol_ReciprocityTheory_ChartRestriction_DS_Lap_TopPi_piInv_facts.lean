-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TopPi.piInv_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:46:22.003662+00:00
-- url     : https://prove2.me/submissions/8d78c71b-70c5-4461-bbce-a5fea199ec77

import Definitions.hex_a7.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SIntShiftEqSmul
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_9f.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_IsClosedUWset
import Theorems.hex_87.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopPi_inv_mem_UWset
import Theorems.hex_95.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopPi_isClosed_UWset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_82.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_hcTypeW_uRep
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
open ReciprocityTheory.ChartRestriction.DS.Lap
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) {Vp : Type} [NormedAddCommGroup Vp]
    [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp] (π : Mat k r → (Vp →L[ℂ] Vp))
    (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (hz : Formalism.QuantumDeterminants.inWb k r z) (hT : 0 < Formalism.QuantumDeterminants.Tz k r z)
    (hπ : Formalism.MainNotions.S.IsHCTypeW k r z u π) (hμW : Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW)
    (hμN : Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN) :
    AEStronglyMeasurable (fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r => π (Matrix.of p.1)⁻¹) (μW.prod μN) ∧
      ∀ᵐ p ∂(μW.prod μN), ∀ v : Vp, ‖π (Matrix.of p.1)⁻¹ v‖ = ‖v‖ := by
  have hπU := hcTypeW_uRep k r z u Vp π hz hT hπ
  have := hμW.1
  have := hμN.1
  have hof : Continuous fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r => (Matrix.of p.1 : Mat k r) :=
    continuous_fst
  have hTae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r z :=
    Measure.quasiMeasurePreserving_fst.ae (ae_iff.2 hμW.2.2.1)
  have hTc : IsClosed {p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r | Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r z} :=
    (isClosed_UWset z).preimage hof
  have hπc : ContinuousOn π (Formalism.QuantumDeterminants.UWset k r z) := continuousOn_clm_apply.2 hπU.2.2
  have hinv : ContinuousOn (fun g : Mat k r => g⁻¹) (Formalism.QuantumDeterminants.UWset k r z) := by
    intro g hg
    have hgi : g⁻¹ * g = 1 := ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_inv_mul k r hg.1
    have hu : IsUnit g.det := Matrix.isUnit_det_of_left_inverse hgi
    have hc := NormedRing.inverse_continuousAt hu.unit
    rw [IsUnit.unit_spec] at hc
    exact (continuousAt_matrix_inv g hc).continuousWithinAt
  have hcont : ContinuousOn (fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r => π (Matrix.of p.1)⁻¹)
      {p | Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r z} :=
    hπc.comp (hinv.comp hof.continuousOn fun p hp => hp) fun p hp => inv_mem_UWset hp
  refine ⟨?_, ?_⟩
  · have h := hcont.aestronglyMeasurable (μ := μW.prod μN) hTc.measurableSet
    have hTae' : ∀ᵐ p ∂(μW.prod μN),
        p ∈ {p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r | Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r z} := hTae
    rw [Measure.restrict_eq_self_of_ae_mem hTae'] at h
    exact h
  · filter_upwards [hTae] with p hp v
    exact hπU.2.1 _ (inv_mem_UWset hp) v
end ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
