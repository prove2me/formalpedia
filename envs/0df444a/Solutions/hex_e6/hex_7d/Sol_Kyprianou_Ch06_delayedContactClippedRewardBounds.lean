-- Prove2me | solution 1 for Kyprianou.Ch06.delayedContactClippedRewardBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:42:57.961644+00:00
-- url     : https://prove2.me/submissions/46f97628-9954-4cf3-9983-4fde3e5ade09

import Theorems.hex_74.hex_07.Thm_Kyprianou_Ch06_continuousClockCappedDelayedInverseValue
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The chronological clipped delayed-contact rewards are bounded by the clock
at the enlarged horizon, and exhaust the original horizon when clipping is inactive. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (d r : NNReal) (T : ℕ → WithTop NNReal) (h0 : T 0 = 0)
    (hT : ∀ n, T (n+1) =
      if T n = ⊤ then ⊤
      else inverseLocalTime L (L ((T n).untopD 0+d) w) w)
    (N : ℕ) (hN : r+d ≤ (N:NNReal)*d) (delta : ℝ) (hdelta : 0 ≤ delta) :
    let Y (i : ℕ) := if T i ≤ (r:WithTop NNReal) then
      min delta ((L ((T i).untopD 0+d) w:ℝ)-(L ((T i).untopD 0) w:ℝ)) else 0
    (∀ i, 0 ≤ Y i ∧ Y i ≤ delta) ∧
    (∑ i ∈ Finset.range N, Y i) ≤ (L (r+d) w:ℝ) ∧
    ((∀ a : NNReal, a ≤ r →
        (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) →
      (L r w:ℝ) ≤ ∑ i ∈ Finset.range N, Y i) := by
  let Y (i : ℕ) := if T i ≤ (r:WithTop NNReal) then
      min delta ((L ((T i).untopD 0+d) w:ℝ)-(L ((T i).untopD 0) w:ℝ)) else 0
  let U (b : NNReal) (i : ℕ) := (min (T i) (b:WithTop NNReal)).untopD b
  let R (b : NNReal) (i : ℕ) := (L (min (U b i+d) b) w:ℝ)-(L (U b i) w:ℝ)
  have hU (b : NNReal) (i : ℕ) : U b i ≤ b := by
    by_cases h : T i ≤ (b:WithTop NNReal)
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (h.trans_lt (WithTop.coe_lt_top b)))
      have hub : u ≤ b := WithTop.coe_le_coe.mp (hu ▸ h)
      change (min (T i) (b:WithTop NNReal)).untopD b ≤ b
      rw [min_eq_left h,← hu,WithTop.untopD_coe]
      exact hub
    · change (min (T i) (b:WithTop NNReal)).untopD b ≤ b
      rw [min_eq_right (le_of_not_ge h),WithTop.untopD_coe]
  have hR (b : NNReal) (i : ℕ) : 0 ≤ R b i := by
    apply sub_nonneg.mpr
    exact NNReal.coe_le_coe.mpr (hm (le_min (le_add_of_nonneg_right zero_le) (hU b i)))
  have htel (b : NNReal) (hb : b ≤ (N:NNReal)*d) :
      ∑ i ∈ Finset.range N, R b i = (L b w:ℝ) := by
    have hge (a : NNReal) : (a:WithTop NNReal) ≤ inverseLocalTime L (L a w) w := by
      unfold inverseLocalTime
      apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun h => (not_lt_of_ge (hm h.le)) hu)
    have hstep (n : ℕ) : T n + (d:WithTop NNReal) ≤ T (n+1) := by
      rw [hT]
      by_cases h : T n = ⊤
      · simp [h]
      · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp h
        rw [if_neg h,← hu,WithTop.untopD_coe,← WithTop.coe_add]
        exact hge _
    have hbound (n : ℕ) : (((n:NNReal)*d:NNReal):WithTop NNReal) ≤ T n := by
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        rw [Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]
        exact (add_le_add_left ih (d:WithTop NNReal)).trans (hstep n)
    have hUeq (n : ℕ) : L (U b (n+1)) w = L (min (U b n+d) b) w := by
      by_cases hb' : (b:WithTop NNReal) ≤ T n
      · have hmono : T n ≤ T (n+1) := by
          calc
            T n ≤ T n + (d:WithTop NNReal) :=
              le_add_of_nonneg_right (by exact_mod_cast (show 0 ≤ d from zero_le))
            _ ≤ T (n+1) := hstep n
        simp only [U,min_eq_right hb',min_eq_right (hb'.trans hmono),WithTop.untopD_coe]
        rw [min_eq_right (le_add_of_nonneg_right (show 0 ≤ d from zero_le))]
      · have hfin : T n ≠ ⊤ := ne_of_lt ((lt_of_not_ge hb').trans_le le_top)
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hu' : T n ≤ (b:WithTop NNReal) := (lt_of_not_ge hb').le
        have hUn : U b n = u := by
          change (min (T n) (b:WithTop NNReal)).untopD b = u
          rw [min_eq_left hu',← hu,WithTop.untopD_coe]
        rw [hUn]
        dsimp only [U]
        rw [hT,if_neg hfin,← hu,WithTop.untopD_coe]
        exact continuousClockCappedDelayedInverseValue L w hm hc hz (u+d) b
    have hsum (k : ℕ) : (∑ n ∈ Finset.range k,
        ((L (U b (n+1)) w:ℝ)-(L (U b n) w:ℝ))) =
        (L (U b k) w:ℝ)-(L (U b 0) w:ℝ) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,ih]; ring
    have hU0 : U b 0 = 0 := by
      change (min (T 0) (b:WithTop NNReal)).untopD b = 0
      have hmin : min (T 0) (b:WithTop NNReal) = (0:WithTop NNReal) := by
        rw [h0]
        exact min_eq_left (show (0:WithTop NNReal) ≤ (b:WithTop NNReal) from WithTop.coe_le_coe.mpr zero_le)
      rw [hmin]
      rfl
    have hUN : U b N = b := by
      change (min (T N) (b:WithTop NNReal)).untopD b = b
      rw [min_eq_right ((WithTop.coe_le_coe.mpr hb).trans (hbound N)),WithTop.untopD_coe]
    calc
      _ = ∑ i ∈ Finset.range N, ((L (U b (i+1)) w:ℝ)-(L (U b i) w:ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [R]
        rw [← hUeq i]
      _ = (L (U b N) w:ℝ)-(L (U b 0) w:ℝ) := hsum N
      _ = _ := by simp [hUN,hU0,hz]
  change (∀ i, 0 ≤ Y i ∧ Y i ≤ delta) ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : T i ≤ (r:WithTop NNReal)
    · dsimp only [Y]
      rw [if_pos hi]
      exact ⟨le_min hdelta (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hm
        (le_add_of_nonneg_right zero_le)))),min_le_left _ _⟩
    · dsimp only [Y]
      rw [if_neg hi]
      exact ⟨le_rfl,hdelta⟩
  · rw [← htel (r+d) hN]
    apply Finset.sum_le_sum
    intro i _
    change Y i ≤ R (r+d) i
    by_cases hi : T i ≤ (r:WithTop NNReal)
    · have hfin : T i ≠ ⊤ := ne_of_lt (hi.trans_lt (WithTop.coe_lt_top r))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hur : u ≤ r := WithTop.coe_le_coe.mp (hu ▸ hi)
      have hub : u ≤ r+d := hur.trans (le_add_of_nonneg_right zero_le)
      have hUd : U (r+d) i = u := by
        change (min (T i) ((r+d:NNReal):WithTop NNReal)).untopD (r+d) = u
        rw [min_eq_left (hi.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le))),← hu,WithTop.untopD_coe]
      rw [show Y i = min delta ((L (u+d) w:ℝ)-(L u w:ℝ)) from by
        dsimp only [Y]
        rw [if_pos hi,← hu,WithTop.untopD_coe]]
      unfold R
      rw [hUd,min_eq_left (show u+d ≤ r+d by gcongr)]
      exact min_le_right _ _
    · rw [show Y i = 0 from if_neg hi]
      exact hR _ _
  · intro hclip
    rw [← htel r ((le_add_of_nonneg_right (show 0 ≤ d from zero_le)).trans hN)]
    apply Finset.sum_le_sum
    intro i _
    change R r i ≤ Y i
    by_cases hi : T i ≤ (r:WithTop NNReal)
    · have hfin : T i ≠ ⊤ := ne_of_lt (hi.trans_lt (WithTop.coe_lt_top r))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hur : u ≤ r := WithTop.coe_le_coe.mp (hu ▸ hi)
      have hUr : U r i = u := by
        change (min (T i) (r:WithTop NNReal)).untopD r = u
        rw [min_eq_left hi,← hu,WithTop.untopD_coe]
      rw [show Y i = min delta ((L (u+d) w:ℝ)-(L u w:ℝ)) from by
        dsimp only [Y]
        rw [if_pos hi,← hu,WithTop.untopD_coe],min_eq_right (hclip u hur)]
      unfold R
      rw [hUr]
      gcongr
      exact hm (min_le_left _ _)
    · have hUr : U r i = r := by
        change (min (T i) (r:WithTop NNReal)).untopD r = r
        rw [min_eq_right (le_of_not_ge hi),WithTop.untopD_coe]
      rw [show Y i = 0 from if_neg hi]
      unfold R
      rw [hUr,min_eq_right (le_add_of_nonneg_right zero_le),sub_self]
