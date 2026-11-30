-- Prove2me | solution 1 for RecGaussColoring.Main.B1w.dense_progress
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:03:09.95068+00:00
-- url     : https://prove2.me/submissions/86ca35f2-cc38-4c99-8b74-93e70da7d8ef

import Theorems.hex_ee.hex_3d.Thm_RecGaussColoring_Main_DN_alg_ram
import Theorems.hex_da.hex_42.Thm_RecGaussColoring_Main_DN_common_phase_sound
import Theorems.hex_47.hex_22.Thm_RecGaussColoring_Main_DN_triple_run_sound
import Theorems.hex_cd.hex_52.Thm_RecGaussColoring_Main_DN_common_phase_none
import Theorems.hex_eb.hex_eb.Thm_RecGaussColoring_Main_DN_initial_phase
import Theorems.hex_c1.hex_e0.Thm_RecGaussColoring_Main_DN_rounds_complete
import Theorems.hex_2e.hex_fd.Thm_RecGaussColoring_Main_DN_params_exist

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

open RecGaussColoring.Main RecGaussColoring.Main.DN

lemma dnGlue_progress_mono {C f f' : ℝ} (hC : 0 ≤ C) (hf : f ≤ f') {I : Graph3} {out : List ℤ}
    (h : IsProgress C f I out) : IsProgress C f' I out := by
  rcases h with ⟨pl, h1, S, hS, hI, hle⟩ | ⟨pl, S, h1, hS, hI, hne, hle⟩ | h3
  · refine Or.inl ⟨pl, h1, S, hS, hI, hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC) (by positivity)
  · refine Or.inr (Or.inl ⟨pl, S, h1, hS, hI, hne, hle.trans ?_⟩)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC) (by positivity)
  · exact Or.inr (Or.inr h3)

lemma dnGlue_minDeg_le (I : Graph3) (hn : 1 ≤ I.n) : (minDeg I : ℝ) ≤ (I.n : ℝ) := by
  classical
  have : minDeg I ≤ I.n := by
    unfold minDeg
    have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
    have h1 := SimpleGraph.minDegree_le_maxDegree I.G
    have h2 := SimpleGraph.maxDegree_lt_card_verts I.G
    simp only [Fintype.card_fin] at h2
    convert (h1.trans h2.le) using 2
  exact_mod_cast this

theorem solution (β θ : ℝ) (hβ : 1/2 < β) (hβ1 : β < 1) (hθ : (1-β)/2 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
        (fun I out => IsProgress C (softPower θ 0 I.n) I out) := by
  -- internal exponent θ'
  obtain ⟨θ', hθ'1, hθ'2⟩ := exists_between (lt_min hθ (show (1 - β) / 2 < 1 / 4 by linarith))
  have hθ'θ : θ' < θ := lt_of_lt_of_le hθ'2 (min_le_left _ _)
  have hθ'q : θ' < 1 / 4 := lt_of_lt_of_le hθ'2 (min_le_right _ _)
  have hθ'0 : 0 < θ' := lt_of_le_of_lt (by linarith) hθ'1
  -- Approx-IS depth and bin ratio
  obtain ⟨l, hl⟩ := exists_nat_gt (4 / (2 * β - 1))
  have hl' : 4 / ((l : ℝ) + 1) < 2 * β - 1 := by
    have h2 : 0 < 2 * β - 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ h2] at hl
    nlinarith
  obtain ⟨ζ, hζ, η, hη, R, n₀r, hR⟩ := rounds_complete β θ' l hβ hβ1 hθ'1 hθ'q hl'
  obtain ⟨Q, aOut, aPsi, n₀p, hP⟩ := params_exist θ θ' η hθ'0 hθ'θ (by linarith) hη
  obtain ⟨n₀i, hI⟩ := initial_phase ζ hζ l (20 * (2 * l + 1)) le_rfl
  set P : Prm := ⟨Q, aOut, aPsi, l, 20 * (2 * l + 1), R⟩ with hPdef
  obtain ⟨prog, p, q, hprog⟩ := alg_ram P
  refine ⟨1, one_pos, max (max n₀r n₀p) (max n₀i 1), prog, p, q, fun I hI' => ?_⟩
  obtain ⟨hrun, hout⟩ := hprog I trivial
  refine ⟨hrun, ?_⟩
  rw [hout]
  obtain ⟨h3c, hdeg, hn⟩ := hI'
  have hnr : n₀r ≤ I.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnp : n₀p ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hni : n₀i ≤ I.n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hP I.n hnp
  have hkk : (P.kk I.n : ℝ) ≤ softPower θ 0 I.n := by
    simp only [softPower, pow_zero, mul_one]; exact hp5
  have hnR : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast hn1
  apply dnGlue_progress_mono zero_le_one hkk
  cases hcp : commonPhase I P with
  | some out =>
    have : alg P I = out := by simp [alg, hcp]
    rw [this]; exact common_phase_sound P I out hcp
  | none =>
    have hG : GlobalOK P I := common_phase_none P I hp1 hp2 hcp
    have hsq : (I.n : ℝ) ^ (1 / 2 : ℝ) ≤ (minDeg I : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)) hdeg
    obtain ⟨x, hx, hx2⟩ := hI P I rfl rfl hni h3c hG hsq
    have hne : tripleRun I P x.1 x.2.1 x.2.2 ≠ none := by
      unfold tripleRun
      split_ifs with hc
      · simp
      · rcases hx2 with hx2 | ⟨hc1, hc2, hc3⟩
        · exact absurd hx2 hc
        · exact hR P I hnr hG hp3 hp4 hp6 hp7 (minDeg I : ℝ) hdeg (dnGlue_minDeg_le I hn1)
            x.1 _ _ _ hc1 hc2 hc3
    have hfs : (tripleList I P).findSome? (fun x => tripleRun I P x.1 x.2.1 x.2.2) ≠ none := by
      intro h0
      rw [List.findSome?_eq_none_iff] at h0
      exact hne (h0 x hx)
    obtain ⟨out, hout'⟩ := Option.ne_none_iff_exists'.mp hfs
    obtain ⟨y, -, hy⟩ := List.exists_of_findSome?_eq_some hout'
    have : alg P I = out := by simp [alg, hcp, hout']
    rw [this]; exact triple_run_sound P I y.1 y.2.1 y.2.2 out hy
