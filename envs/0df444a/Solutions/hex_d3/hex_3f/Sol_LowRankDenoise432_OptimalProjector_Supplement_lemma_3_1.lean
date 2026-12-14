-- Prove2me | solution 1 for LowRankDenoise432.OptimalProjector.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:27.221555+00:00
-- url     : https://prove2.me/submissions/edcd770b-7522-4bc9-b4f7-3f2bfb476f34

import Mathlib
import Definitions.hex_f0.hex_52.Def_HighDimStat_SparseLinear_LInftyNorm
import Definitions.hex_c5.hex_db.Def_LowRankDenoise432_OptimalProjector_Supplement_Regret

open Matrix HighDimStat.SparseLinear LowRankDenoise432.OptimalProjector.Supplement

private theorem path_error_bound {d L : ℕ} {Z : Finset (Fin d → ℝ)}
    (hZ : IsPathFamily Z L) (v z : Fin d → ℝ) (hz : z ∈ Z) :
    |v ⬝ᵥ z| ≤ (L : ℝ) * linfNorm v := by
  have hn : 0 ≤ linfNorm v := Real.iSup_nonneg fun i => abs_nonneg (v i)
  calc
    |v ⬝ᵥ z| ≤ ∑ i, |v i * z i| :=
      Finset.abs_sum_le_sum_abs (fun i => v i * z i) Finset.univ
    _ ≤ ∑ i, z i * linfNorm v := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hZ.2.1 z hz i with hi | hi
      · simp [hi]
      · rw [hi, mul_one, one_mul]
        exact Finite.le_ciSup (fun j => |v j|) i
    _ = (∑ i, z i) * linfNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ (L : ℝ) * linfNorm v := mul_le_mul_of_nonneg_right (hZ.2.2 z hz) hn

theorem solution {d L : ℕ} (Z : Finset (Fin d → ℝ)) (hZ : IsPathFamily Z L)
    (c chat zhat zstar : Fin d → ℝ)
    (hzhat : IsOptimalPath Z chat zhat) (hzstar : IsOptimalPath Z c zstar) :
    c ⬝ᵥ zhat - c ⬝ᵥ zstar ≤ (chat - c) ⬝ᵥ (zstar - zhat) ∧
      (chat - c) ⬝ᵥ (zstar - zhat) ≤ 2 * (L : ℝ) * linfNorm (chat - c) ∧
      ((HasNonoptimal Z c → 2 * (L : ℝ) * linfNorm (chat - c) < pathGap Z c) →
        c ⬝ᵥ zhat - c ⬝ᵥ zstar = 0) := by
  have hreg : c ⬝ᵥ zhat - c ⬝ᵥ zstar ≤ (chat - c) ⬝ᵥ (zstar - zhat) := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
    linarith only [hzhat.2 zstar hzstar.1]
  have hbound : (chat - c) ⬝ᵥ (zstar - zhat) ≤ 2 * (L : ℝ) * linfNorm (chat - c) := by
    rw [dotProduct_sub]
    linarith only [(abs_le.mp (path_error_bound hZ (chat - c) zstar hzstar.1)).2,
      (abs_le.mp (path_error_bound hZ (chat - c) zhat hzhat.1)).1]
  refine ⟨hreg, hbound, ?_⟩
  intro hsmall
  have hopt : optCost Z c = c ⬝ᵥ zstar := by
    have : Nonempty ↥Z := ⟨⟨zstar, hzstar.1⟩⟩
    unfold optCost
    exact le_antisymm (Finite.ciInf_le (fun z : Z => c ⬝ᵥ z.val) ⟨zstar, hzstar.1⟩)
      (le_ciInf fun z => hzstar.2 z.val z.property)
  rcases (hzstar.2 zhat hzhat.1).eq_or_lt with heq | hlt
  · exact sub_eq_zero.mpr heq.symm
  have hbad : optCost Z c < c ⬝ᵥ zhat := hopt.trans_lt hlt
  have hgap : pathGap Z c ≤ c ⬝ᵥ zhat - c ⬝ᵥ zstar := by
    rw [← hopt]
    unfold pathGap
    refine ciInf_le_of_le ?_ ⟨zhat, hzhat.1, hbad⟩ le_rfl
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact sub_nonneg.mpr z.property.2.le
  exact False.elim ((hsmall ⟨zhat, hzhat.1, hbad⟩).not_ge (hgap.trans (hreg.trans hbound)))
