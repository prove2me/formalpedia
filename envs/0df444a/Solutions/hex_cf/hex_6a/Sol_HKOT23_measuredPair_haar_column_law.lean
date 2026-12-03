-- Prove2me | solution 1 for HKOT23.measuredPair_haar_column_law
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:46.543217+00:00
-- url     : https://prove2.me/submissions/274fe30a-5e89-4c12-a291-d3cbe5486625

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_59.hex_c0.Thm_HKOT23_measuredPair_haar_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23

theorem measuredColumn_continuous (d : ℕ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      fun i => z.1.val i z.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  exact continuous_pi (fun i => (continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val))





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) :
    (HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u).map
      (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d => fun i => z.1.val i z.2) =
      IncoherentPurity.Adaptive.uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)) := by
  letI : IsProbabilityMeasure H.law := H.probability
  letI : IsProbabilityMeasure (HKOT23.haarReferenceLaw H) := HKOT23.transportBorelMeasure_probability H.law
  letI := HKOT23.measuredPairLaw_probability (HKOT23.haarReferenceLaw H) u hu
  letI : IsProbabilityMeasure (IncoherentPurity.Adaptive.uniformLaw H
      (Matrix.vecMulVec u.ofLp (star u.ofLp))) :=
    HKOT23.GKKT.uniform_pure_probability hd H u hu
  have hC := (HKOT23.measuredColumn_continuous d).measurable
  letI : IsProbabilityMeasure ((HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u).map
      (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d => fun i => z.1.val i z.2)) :=
    Measure.isProbabilityMeasure_map hC.aemeasurable
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  erw [integral_map hC.aemeasurable f.continuous.aestronglyMeasurable]
  have he := HKOT23.measuredPair_haar_expectation hd H u (Complex.continuous_ofReal.comp f.continuous)
  have heR := congrArg Complex.re he
  simp only [Function.comp_apply,integral_complex_ofReal,Complex.ofReal_re] at heR
  convert heR using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => rfl)
