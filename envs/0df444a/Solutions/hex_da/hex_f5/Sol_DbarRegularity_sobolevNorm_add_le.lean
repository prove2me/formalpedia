-- Prove2me | solution 1 for DbarRegularity.sobolevNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:32:20.915058+00:00
-- url     : https://prove2.me/submissions/81d74971-9be6-4081-a744-17ba64bfe126

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic



namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem sobolevNorm_add_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    sobolevNorm k p U (f + g) ≤ sobolevNorm k p U f + sobolevNorm k p U g := by
  unfold sobolevNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : (j : WithTop ℕ∞) ≤ k := by
    have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact Nat.cast_le.2 h
  replace hf := hf.of_le hjk
  replace hg := hg.of_le hjk
  have hjk : (j : WithTop ℕ∞) ≤ j := le_rfl
  have hcf : ContinuousOn (iteratedFDeriv ℝ j f) U :=
    (hf.continuousOn_iteratedFDerivWithin hjk hU.uniqueDiffOn).congr fun z hz =>
      (iteratedFDerivWithin_of_isOpen j hU hz).symm
  have hcg : ContinuousOn (iteratedFDeriv ℝ j g) U :=
    (hg.continuousOn_iteratedFDerivWithin hjk hU.uniqueDiffOn).congr fun z hz =>
      (iteratedFDerivWithin_of_isOpen j hU hz).symm
  have heq : iteratedFDeriv ℝ j (f + g) =ᵐ[volume.restrict U]
      iteratedFDeriv ℝ j f + iteratedFDeriv ℝ j g := by
    refine (ae_restrict_iff' hU.measurableSet).2 (Filter.Eventually.of_forall fun z hz => ?_)
    have h1 : ContDiffAt ℝ j f z :=
      ((hf.contDiffAt (hU.mem_nhds hz))).of_le hjk
    have h2 : ContDiffAt ℝ j g z :=
      ((hg.contDiffAt (hU.mem_nhds hz))).of_le hjk
    rw [Pi.add_apply]
    exact iteratedFDeriv_add_apply h1 h2
  have m1 : AEStronglyMeasurable (iteratedFDeriv ℝ j f) (volume.restrict U) :=
    hcf.aestronglyMeasurable hU.measurableSet
  have m2 : AEStronglyMeasurable (iteratedFDeriv ℝ j g) (volume.restrict U) :=
    hcg.aestronglyMeasurable hU.measurableSet
  have e1 := eLpNorm_congr_ae (p := p) heq
  have e2 := eLpNorm_add_le m1 m2 hp
  exact e1.trans_le e2

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    sobolevNorm k p U (f + g) ≤ sobolevNorm k p U f + sobolevNorm k p U g :=
  DbarRegularity.sobolevNorm_add_le_aux k p hp U hU f g hf hg
