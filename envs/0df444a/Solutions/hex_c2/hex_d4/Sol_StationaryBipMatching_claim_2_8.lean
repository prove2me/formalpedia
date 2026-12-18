-- Prove2me | solution 1 for StationaryBipMatching.claim_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:25.216+00:00
-- url     : https://prove2.me/submissions/3772b0c9-c47a-4f44-b2e1-cfbc063e5bbf

import Theorems.hex_47.hex_fd.Thm_StationaryBipMatching_corollary_2_7
import Theorems.hex_2d.hex_32.Thm_StationaryBipMatching_proposal_tail_fixed_state

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x)
    (π : (Fin m → ℕ) → ℝ) (hπ : IsStationaryPMF (M.indSystem (M.pOn x)) π) (j : Fin k) (w : ℝ)
    (hw : 0 < w) :
    ∑' q, ENNReal.ofReal (π q) * uniformLaw {u | w ≤ M.proposalReward (M.pOn x) j q u} =
      ENNReal.ofReal (M.expMinR x j w) := by
  classical
  have hp (i l) : 0 ≤ M.pOn x i l ∧ M.pOn x i l ≤ 1 := by
    have ha := div_nonneg (hx.1.1.2.2.2 i) (M.patience_pos i).le
    have he := div_nonneg (hx.1.1.2.2.1 i l) (M.onRate_pos l).le
    refine ⟨div_nonneg he ha,?_⟩
    by_cases hz : x.abandon i / M.patience i = 0
    · simp [Market.pOn,hz]
    exact (div_le_one (lt_of_le_of_ne ha (Ne.symm hz))).mpr (hx.1.2 i l)
  let μ := Measure.pi (fun i => poissonMeasure (x.abandon i / M.patience i).toNNReal)
  let F := fun q : Fin m → ℕ => min 1
    (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j), M.pOn x i j * (q i : ℝ))
  have hnn (q) : 0 ≤ F q := le_min zero_le_one (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i j).1 (Nat.cast_nonneg _))
  have hm : Measurable F := Measurable.of_discrete
  have hi : Integrable F μ := (integrable_const (μ := μ) (1 : ℝ)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (hnn q)]; exact min_le_left ..)
  have hsing (q : Fin m → ℕ) : ENNReal.ofReal (π q) = μ {q} := by
    rw [(corollary_2_7 M x hx).2 π hπ]
    simp [μ,measureReal_def,← ENNReal.toReal_prod]
    exact ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _)
  change _ = ENNReal.ofReal (∫ q, F q ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn),lintegral_countable']
  apply tsum_congr
  intro q
  rw [hsing,proposal_tail_fixed_state M _ hp j q w hw]
  exact mul_comm .. 
