-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_comp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:10.486507+00:00
-- url     : https://prove2.me/submissions/483b3c50-3d97-43c9-a3ff-639e47da22d1

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Integration of fields obtained from complete finite input spaces by
continuous linear maps into the actual Hermitian trace class. The integral is
computed in the complete ambient operator space and identified by injectivity;
no completeness of the infinite-dimensional trace-class type is assumed.
Finite dimensionality concerns a linear span of operators, never their ranks
or the dimension of an adversarial output Hilbert space. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X Y V H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution [CompleteSpace V] [SeparableSpace H]
    (Φ : V →L[ℝ] HermitianTC H) {f : X → V} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (Φ (f x))) :
    densityIntegral (fun x => Φ (f x)) μ = Φ (∫ x, f x ∂μ) := by
  apply operator_injective
  rw [densityIntegral_operator (Φ.integrable_comp hf) hp]
  exact ((operatorCLM (H := H)).comp Φ).integral_comp_comm hf
