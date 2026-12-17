-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P17.fisher_convexity_beamSplitter
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T11:33:52.825253+00:00
-- url     : https://prove2.me/submissions/0f0906dd-21ed-4ee2-9964-770d1e76322d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8d.hex_3f.Thm_QAlgorithms_Papers_Independent_Next46_P17_fisher_directional_beamSplitter
import Definitions.hex_45.hex_60.Def_QAlgorithms_Papers_Independent_Next46_P17
noncomputable section

open Filter MeasureTheory

open scoped ENNReal BigOperators Topology

open QAlgorithms.Papers.Independent.Next46.P17

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass IsTraceClassChannel productCoeff tensorApply)

open QAlgorithms.Papers.Independent.Frontier18.P07
  (extendedEntropyNats extendedRelativeEntropyNats)

open QAlgorithms.Papers.Independent.Claimed50.P19 (productWeyl FiniteMeanEnergy PhysicalCovariance Cov FockIndex covarianceCharacteristicValue)

open QAlgorithms.Papers.Independent.Frontier30.P08 (interleavedSymplecticForm)


theorem solution {n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam : 0 < lam) (hlamOne : lam < 1)
    (rhoX rhoY : State (FockIndex n))
    (hX : TotalFisherRegular rhoX.coefficients) (hY : TotalFisherRegular rhoY.coefficients)
    (hOut : TotalFisherRegular (beamSplitter lam
      (productCoeff rhoX.coefficients rhoY.coefficients))) :
    totalFisher (beamSplitter lam (productCoeff rhoX.coefficients rhoY.coefficients)) ≤
    lam * totalFisher rhoX.coefficients + (1 - lam) * totalFisher rhoY.coefficients := by
  have h (R : Fin n × Fin 2) := fisher_directional_beamSplitter hn lam
    (Real.sqrt lam) (Real.sqrt (1-lam)) hlam hlamOne R rhoX rhoY (hX R) (hY R) (hOut R)
  have e : Real.sqrt lam * Real.sqrt lam + Real.sqrt (1-lam) * Real.sqrt (1-lam) = 1 := by
    rw [Real.mul_self_sqrt hlam.le,Real.mul_self_sqrt (by linarith)]
    ring
  simp only [e,one_pow,one_mul,Real.sq_sqrt hlam.le,Real.sq_sqrt (show 0 ≤ 1-lam by linarith)] at h
  unfold totalFisher
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun R _ => h R
