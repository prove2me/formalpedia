-- Prove2me | solution 1 for HKOT23.averagedMoment_mconv
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:57.526702+00:00
-- url     : https://prove2.me/submissions/0be7b5e0-ab9f-4438-a69b-6b08c8b55825

import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory

namespace HKOT23

noncomputable local instance convolutionUnitarySecondCountable (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) := by
  letI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology













end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23















theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23
attribute [local instance] HKOT23.convolutionUnitarySecondCountable

theorem solution (d k : ℕ)
    (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    averagedMoment d k (μ.mconv ν)=averagedMoment d k μ*averagedMoment d k ν := by
  have hcont : Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ ×
      Matrix.unitaryGroup (Fin d) ℂ => unitaryMomentMap d k (z.1*z.2)) :=
    (HKOT23.unitaryMomentMap_continuous d k).comp continuous_mul
  have hi : Integrable (fun z : Matrix.unitaryGroup (Fin d) ℂ ×
      Matrix.unitaryGroup (Fin d) ℂ => unitaryMomentMap d k (z.1*z.2)) (μ.prod ν) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold averagedMoment Measure.mconv
  rw [integral_map (by fun_prop) (HKOT23.unitaryMomentMap_continuous d k).aestronglyMeasurable]
  rw [integral_prod _ hi]
  simp_rw [HKOT23.unitaryMomentMap_mul,integral_const_mul_of_integrable (HKOT23.unitaryMomentMap_integrable d k ν)]
  exact integral_mul_const_of_integrable (HKOT23.unitaryMomentMap_integrable d k μ)
