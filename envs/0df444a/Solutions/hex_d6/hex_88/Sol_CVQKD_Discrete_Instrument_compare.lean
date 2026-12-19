-- Prove2me | solution 1 for CVQKD.Discrete.Instrument.compare
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:29:02.232936+00:00
-- url     : https://prove2.me/submissions/09fa2204-6546-4d34-ae0b-05131fa25cf0

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_92.hex_46.Thm_CVQKD_Discrete_Instrument_compatible
import Theorems.hex_8f.hex_48.Thm_CVQKD_Discrete_Instrument_roots
import Theorems.hex_14.hex_94.Thm_CVQKD_Discrete_capped_distance
import Theorems.hex_51.hex_28.Thm_CVQKD_Discrete_compatible_integrable

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (D : Instrument H J E)
open CVQKD.Discrete.Instrument

theorem solution {u v : X → J → H}
    (hu : Integrable (fun z => D.emit (u z)) μ)
    (hu' : ∀ j, AEStronglyMeasurable (fun z => u z j) μ)
    (hv' : ∀ j, AEStronglyMeasurable (fun z => v z j) μ)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ W : J → H →L[ℂ] H, (∀ a, ∑ j, ‖W j a‖^2 = ‖a‖^2) →
      (∫⁻ z, ∑ j, mass (W j (u z j - v z j)) ∂μ) ≤ ENNReal.ofReal δ) :
    let x := fun z => D.emit (u z)
    let y := fun z => D.emit (v z)
    Integrable y μ ∧ (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ := by
  let d := fun z => D.emit (u z - v z)
  have hc := fun z => D.compatible (u z) (v z)
  have hm : AEStronglyMeasurable d μ :=
    D.emit_meas (v := fun z => u z - v z) (fun j => (hu' j).sub (hv' j))
  obtain ⟨W,hW,hw⟩ := D.roots
  have he (z : X) : ENNReal.ofReal (realTrace (d z)) =
      ∑ j, mass (W j (u z j - v z j)) := by
    rw [show realTrace (d z) = _ from hW (u z - v z),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rfl
  have hn : ∀ᵐ z ∂μ, 0 ≤ realTrace (d z) :=
    Eventually.of_forall (fun z => (hc z).gap.trace_nonneg)
  have hl : (∫⁻ z, ENNReal.ofReal (realTrace (d z)) ∂μ) ≤ ENNReal.ofReal δ := by
    simp_rw [he]
    exact h W hw
  have hi : Integrable (fun z => realTrace (d z)) μ :=
    ⟨traceCLM.continuous.comp_aestronglyMeasurable hm,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hdi := integrable_of_positive_trace hm (Eventually.of_forall fun z => (hc z).gap) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hl
  have hv := compatible_integrable hu hdi (D.emit_meas hv') hc
  exact ⟨hv,capped_distance hu hv hdi hc ((ENNReal.ofReal_le_ofReal_iff hd).mp hl)⟩
