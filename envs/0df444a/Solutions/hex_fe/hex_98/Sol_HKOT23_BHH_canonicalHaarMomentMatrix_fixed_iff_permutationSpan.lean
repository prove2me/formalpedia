-- Prove2me | solution 1 for HKOT23.BHH.canonicalHaarMomentMatrix_fixed_iff_permutationSpan
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:39.683527+00:00
-- url     : https://prove2.me/submissions/18e0c819-ce79-4992-9af5-61164fd886df

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_eb.hex_fb.Thm_HKOT23_BHH_global_moment_invariant_iff_permutationSpan
import Theorems.hex_b2.hex_0c.Thm_HKOT23_BHH_haar_average_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (d k : ℕ)
    (x : HKOT23.MomentIndex d k → ℂ) :
    (HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVec x=x ↔ x ∈ HKOT23.BHH.permutationMomentSpan d k := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := HKOT23.BHH.canonicalHaar_probability d
  letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar d) := HKOT23.BHH.canonicalHaar_leftInvariant d
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex d k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex d k => ℂ)))
  have h := HKOT23.BHH.haar_average_fixed_iff (QAlgorithms.Schur.unitaryHaar d) (HKOT23.BHH.unitaryMomentHom d k)
    (HKOT23.unitaryMomentMap_integrable d k _) (WithLp.toLp 2 x)
  have hp : (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex d k) (𝕜 := ℂ))
      (HKOT23.BHH.canonicalHaarMomentMatrix d k)=HKOT23.averagedMoment d k (QAlgorithms.Schur.unitaryHaar d) :=
    (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex d k) (𝕜 := ℂ)).apply_symm_apply _
  rw [← HKOT23.BHH.global_moment_invariant_iff_permutationSpan]
  constructor
  · intro hx
    apply h.mp
    change HKOT23.averagedMoment d k (QAlgorithms.Schur.unitaryHaar d) (WithLp.toLp 2 x)=_
    rw [← hp,Matrix.toEuclideanCLM_toLp,hx]
  · intro hx
    have hh := h.mpr hx
    change HKOT23.averagedMoment d k (QAlgorithms.Schur.unitaryHaar d) (WithLp.toLp 2 x)=_ at hh
    rw [← hp,Matrix.toEuclideanCLM_toLp] at hh
    exact congrArg WithLp.ofLp hh
