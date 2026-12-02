-- Prove2me | solution 1 for HKOT23.measuredPair_column_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:40:08.583168+00:00
-- url     : https://prove2.me/submissions/7449d49d-26a1-4fb3-80f2-7bd08dd047e0

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open MeasureTheory

namespace HKOT23

theorem singleBornWeight_measurable {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Measurable (singleBornWeight u) := by
  apply measurable_from_prod_countable_left
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Continuous.measurable
  unfold singleBornWeight
  simp only [Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct]
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun i _ => (he _ _).star.mul continuous_const)







end HKOT23

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

theorem singleBornWeight_continuous {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (singleBornWeight u) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold singleBornWeight
  simp only [Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct]
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun i _ => (he _ _).star.mul continuous_const)

theorem measuredColumnMonomial_continuous {d k : ℕ} (rows cols : Fin k → Fin d) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  simp only [columnMonomial,columnProjector,Matrix.vecMulVec,Matrix.of_apply]
  exact continuous_finsetProd _ (fun q _ => (he _ _).mul (he _ _).star)





end HKOT23

end
set_option autoImplicit false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d k : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    (∫ z, columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols
      ∂HKOT23.measuredPairLaw μ u) = averagedBornMoment μ u rows cols := by
  let f := fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
    (HKOT23.singleBornWeight u z : ℂ)*columnMonomial
      (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp (HKOT23.singleBornWeight_continuous u)).mul
      (HKOT23.measuredColumnMonomial_continuous rows cols)
  have hfi : Integrable f (μ.prod Measure.count) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold HKOT23.measuredPairLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (HKOT23.singleBornWeight_measurable u).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      (ENNReal.ofReal (HKOT23.singleBornWeight u z)).toReal •
        columnMonomial (z.1 : Matrix (Fin d) (Fin d) ℂ) z.2 rows cols)=f := by
    funext z
    have hw : 0 ≤ HKOT23.singleBornWeight u z := Complex.normSq_nonneg _
    rw [ENNReal.toReal_ofReal hw,Complex.real_smul]
  rw [heq,integral_prod f hfi]
  simp only [integral_count]
  rfl
