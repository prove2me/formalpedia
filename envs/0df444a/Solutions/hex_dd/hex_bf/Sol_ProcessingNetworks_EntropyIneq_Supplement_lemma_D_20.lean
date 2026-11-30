-- Prove2me | solution 1 for ProcessingNetworks.EntropyIneq.Supplement.lemma_D_20
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T13:19:56.316632+00:00
-- url     : https://prove2.me/submissions/c5933140-101d-4290-9d56-148c12e30cef

import Mathlib
import Definitions.hex_41.hex_ff.Def_ProcessingNetworks_EntropyIneq_Supplement_RegularCTMC

open Filter Topology
open scoped ENNReal NNReal

namespace ProcessingNetworks.EntropyIneq.Supplement

open MatrixAnalytic.ProductForm
open ProcessingNetworks.Stability

variable {S : Type*} [Countable S] [DecidableEq S]

private theorem transition_pos_of_two (M : RegularCTMC S) {s t : ℝ≥0} {i j k : S}
    (hij : 0 < M.transition s i j) (hjk : 0 < M.transition t j k) :
    0 < M.transition (s + t) i k := by
  rw [M.transition_add, PMF.bind_apply]
  exact (ENNReal.mul_pos hij.ne' hjk.ne').trans_le (ENNReal.le_tsum j)

private theorem diagonal_pos_near_zero (M : RegularCTMC S) (i : S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ≥0, (h : ℝ) < ε → 0 < M.transition h i i := by
  have hd := (M.transition_generator i i).continuousWithinAt
  have hvalue : (M.transition (Real.toNNReal 0) i i).toReal = 1 := by
    simp [M.transition_zero, PMF.pure_apply]
  have hev : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < (M.transition (Real.toNNReal t) i i).toReal := by
    have hlim := (hd.mono Set.Ioi_subset_Ici_self).tendsto
    rw [hvalue] at hlim
    exact hlim.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hes⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨ε, hε, fun h hh => ?_⟩
  rcases eq_or_ne h 0 with rfl | hne
  · simp [M.transition_zero, PMF.pure_apply]
  · have hpos : 0 < (h : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne)
    have hs : 0 < (M.transition (Real.toNNReal (h : ℝ)) i i).toReal := hes ⟨hpos, hh⟩
    simpa only [Real.toNNReal_coe] using (ENNReal.toReal_pos_iff.mp hs).1

/-- Every state has positive transition probability back to itself at every finite time. -/
theorem RegularCTMC.diagonal_pos (M : RegularCTMC S) (h : ℝ≥0) (i : S) :
    0 < M.transition h i i := by
  obtain ⟨ε, hε, hsmall⟩ := diagonal_pos_near_zero M i
  obtain ⟨n, hn⟩ := exists_nat_gt ((h : ℝ) / ε)
  have hnpos : 0 < (n : ℝ) := (div_nonneg h.coe_nonneg hε.le).trans_lt hn
  have hnzero : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hnpos.ne'
  let d : ℝ≥0 := h / n
  have hd : (d : ℝ) < ε := by
    change (h : ℝ) / (n : ℝ) < ε
    exact (div_lt_iff₀ hnpos).2 (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hn)
  have hnsmul : n • d = h := by
    rw [nsmul_eq_mul, show d = h / n from rfl, mul_comm, div_mul_cancel₀ _ hnzero]
  have hpow (m : ℕ) : 0 < M.transition (m • d) i i := by
    induction m with
    | zero => simp [M.transition_zero, PMF.pure_apply]
    | succ m ih =>
      rw [succ_nsmul]
      exact transition_pos_of_two M ih (hsmall d hd)
  rw [← hnsmul]
  exact hpow n

private theorem jump_edge_pos_at (M : RegularCTMC S) {i j : S}
    (hedge : 0 < ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator i j)
    {h : ℝ≥0} (hh : 0 < h) : 0 < M.transition h i j := by
  change 0 < ENNReal.ofReal (jumpP M.generator i j) at hedge
  rw [ENNReal.ofReal_pos, jumpP] at hedge
  have hne : j ≠ i := by
    intro he
    simp [he] at hedge
  rw [if_neg hne] at hedge
  have hrate : 0 < holdRate M.generator i := neg_pos.mpr (M.isGenerator.2.1 i)
  have hg : 0 < M.generator i j := (div_pos_iff.mp hedge).elim And.left
    (fun hneg => (not_lt_of_ge hrate.le hneg.2).elim)
  let f (t : ℝ) := (M.transition (Real.toNNReal t) i j).toReal
  have hf : f 0 = 0 := by simp [f, M.transition_zero, PMF.pure_apply, hne]
  have hd : HasDerivWithinAt f (M.generator i j) (Set.Ioi (0 : ℝ)) 0 :=
    (M.transition_generator i j).mono Set.Ioi_subset_Ici_self
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd
  have hev : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < slope f 0 t :=
    hlim.eventually (lt_mem_nhds hg)
  obtain ⟨ε, hε, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let r : ℝ := min ε (h : ℝ) / 2
  have hmin : 0 < min ε (h : ℝ) := lt_min hε (NNReal.coe_pos.2 hh)
  have hr : 0 < r := half_pos hmin
  have hre : r < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hrh : r < (h : ℝ) := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hslope : 0 < slope f 0 r := hI ⟨hr, hre⟩
  rw [slope_def_field, hf, sub_zero, sub_zero] at hslope
  have ht : 0 < M.transition (Real.toNNReal r) i j :=
    (ENNReal.toReal_pos_iff.mp ((div_pos_iff.mp hslope).elim And.left
      (fun hneg => (not_lt_of_ge hr.le hneg.2).elim))).1
  have hle : Real.toNNReal r ≤ h := by
    exact Real.toNNReal_le_iff_le_coe.2 hrh.le
  have he : Real.toNNReal r + (h - Real.toNNReal r) = h := add_tsub_cancel_of_le hle
  rw [← he]
  exact transition_pos_of_two M ht (M.diagonal_pos _ j)

private theorem jump_path_pos_at (M : RegularCTMC S) (n : ℕ) {i j : S}
    (hpath : 0 < stepIter (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator) n i j)
    {h : ℝ≥0} (hh : 0 < h) : 0 < M.transition h i j := by
  induction n generalizing i j h with
  | zero =>
    have he : j = i := by
      by_contra hne
      simp [stepIter, PMF.pure_apply, hne] at hpath
    subst j
    exact M.diagonal_pos h i
  | succ n ih =>
    let J := ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator
    have hsum : 0 < ∑' k, J i k * stepIter J n k j := by
      simpa only [J, stepIter, PMF.bind_apply] using hpath
    have hex : ∃ k, J i k * stepIter J n k j ≠ 0 := by
      by_contra! hn
      exact hsum.ne' (ENNReal.tsum_eq_zero.2 hn)
    obtain ⟨k, hk⟩ := hex
    have hfirst : 0 < J i k := pos_iff_ne_zero.2 fun hz => hk (by simp [hz])
    have hlast : 0 < stepIter J n k j := pos_iff_ne_zero.2 fun hz => hk (by simp [hz])
    have hhalf : 0 < h / 2 := half_pos hh
    rw [← add_halves h]
    exact transition_pos_of_two M (jump_edge_pos_at M hfirst hhalf) (ih hlast hhalf)

/-- The positive-time transition kernel of an irreducible regular CTMC has full support. -/
theorem RegularCTMC.transition_pos (M : RegularCTMC S)
    (hirr : Irreducible (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator))
    {h : ℝ≥0} (hh : 0 < h) (i j : S) : 0 < M.transition h i j := by
  obtain ⟨n, hn⟩ := hirr i j
  exact jump_path_pos_at M n hn hh

end ProcessingNetworks.EntropyIneq.Supplement

open ProcessingNetworks.EntropyIneq.Supplement

theorem solution {S : Type*} [Countable S] [DecidableEq S]
    (M : RegularCTMC S)
    (hirr : ProcessingNetworks.Stability.Irreducible
      (ProcessingNetworks.CTMCFoster.jumpPMF M.isGenerator))
    (h : ℝ≥0) (hh : 0 < h) :
    ProcessingNetworks.Stability.Irreducible (fun i => M.transition h i) ∧
      ∀ i : S, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        0 < ProcessingNetworks.Stability.stepIter (fun x => M.transition h x) n i i := by
  open ProcessingNetworks.Stability in
  constructor
  · intro i j
    refine ⟨1, ?_⟩
    have hp := M.transition_pos hirr hh i j
    simpa [stepIter, PMF.bind_pure] using hp
  · intro i
    have hsteps (n : ℕ) : 0 < stepIter (fun x => M.transition h x) n i i := by
      induction n with
      | zero => simp [stepIter, PMF.pure_apply]
      | succ n ih =>
        rw [stepIter, PMF.bind_apply]
        exact (ENNReal.mul_pos (M.diagonal_pos h i).ne' ih.ne').trans_le (ENNReal.le_tsum i)
    exact ⟨0, fun n _ => hsteps n⟩
