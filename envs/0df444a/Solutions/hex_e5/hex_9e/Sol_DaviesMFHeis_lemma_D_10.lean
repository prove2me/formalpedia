-- Prove2me | solution 1 for DaviesMFHeis.lemma_D_10
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T20:20:02.654173+00:00
-- url     : https://prove2.me/submissions/414a1936-68c8-4043-8f31-c833b748679a

/- Adapted from the Apache-2.0 Formal Papers formalization of arXiv:2607.21798v1. -/
import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set DaviesMFHeis
open scoped Topology ContDiff
namespace DaviesPortAux
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring

/-- First derivative in Appendix D.3. -/
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring

private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring

/-- Second derivative in Appendix D.3. -/
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]
private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
theorem spinFreeEnergy_left_slope_lower {β : ℝ} (hβ : 2 < β) {n : ℕ}
    (hn : 2 ≤ n) (hsize : β + 2 ≤ (β - 2) * n) {x : ℝ}
    (hx : x ∈ Icc (1 / Real.sqrt n) (Real.sqrt (1 - 2 / β))) :
    |iteratedDeriv 2 (spinFreeEnergy β) 0| / 2 * (1 / Real.sqrt n) ≤
      |deriv (spinFreeEnergy β) x| := by
  let h := 1 / Real.sqrt n
  let t := Real.sqrt (1 - 2 / β)
  let f := spinFreeEnergy β
  change x ∈ Icc h t at hx
  have hβp : 0 < β := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < h := by dsimp [h]; positivity
  have hh : h ^ 2 = 1 / (n : ℝ) := by
    dsimp [h]
    rw [div_pow, Real.sq_sqrt hnp.le, one_pow]
  have ht' : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ht'.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have ht0 := hp.le.trans (hx.1.trans hx.2)
  have hh1 := (hx.1.trans hx.2).trans_lt ht1
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by simp [f, deriv_spinFreeEnergy β hzero]
  have hD20 : iteratedDeriv 2 f 0 = 1 - β / 2 := by
    rw [deriv2_spinFreeEnergy β hzero]
    simp
    ring
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hanti : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun y hy => ⟨hy.1, hy.2.trans_lt ht1⟩)
    intro y hy
    rw [interior_Icc] at hy
    have := strictMonoOn_curvature_spinFreeEnergy β ⟨hy.1.le, hy.2.trans ht1⟩ ⟨ht0, ht1⟩ hy.2
    simpa [iteratedDeriv_succ] using this.trans_eq hcurv
  have hdh : iteratedDeriv 2 f h ≤ (1 - β / 2) / 2 := by
    have hpos : 0 < 1 - 1 / (n : ℝ) := by
      apply sub_pos.mpr ((div_lt_one hnp).mpr _)
      linarith
    rw [deriv2_spinFreeEnergy β ⟨by linarith, hh1⟩, hh]
    have hz : 1 / (1 - 1 / (n : ℝ)) ≤ (β + 2) / 4 := by
      rw [div_le_iff₀ hpos]
      field_simp
      linarith only [hsize]
    linarith only [hz]
  obtain ⟨c, hcm, hc'⟩ := exists_deriv_eq_slope (deriv f) hp
    (hc.mono fun y hy => ⟨hy.1, hy.2.trans_lt hh1⟩)
    (fun y hy => (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1],
      hy.2.trans hh1⟩).differentiableAt.differentiableWithinAt)
  rw [hD0, sub_zero, sub_zero] at hc'
  have hle := (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn
    (show c ∈ Ico 0 1 from ⟨hcm.1.le, hcm.2.trans hh1⟩) ⟨hp.le, hh1⟩ hcm.2.le
  have hc'' : iteratedDeriv 2 f c = deriv f h / h := by simpa [iteratedDeriv_succ] using hc'
  rw [hc''] at hle
  have hle' := (div_le_iff₀ hp).mp (hle.trans hdh)
  have hx' := hanti.antitoneOn ⟨hp.le, hx.1.trans hx.2⟩ ⟨hp.le.trans hx.1, hx.2⟩ hx.1
  change |iteratedDeriv 2 f 0| / 2 * h ≤ |deriv f x|
  rw [hD20, abs_of_neg (by linarith)]
  exact (show -(1 - β / 2) / 2 * h ≤ -(deriv f x) by linarith).trans (neg_le_abs _)

/-- The size condition in the explicit form of Lemma D.10 holds eventually for every
fixed low-temperature parameter. -/
theorem eventually_spinFreeEnergy_left_slope_lower {β : ℝ} (hβ : 2 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ Icc (1 / Real.sqrt n) (Real.sqrt (1 - 2 / β)),
      |iteratedDeriv 2 (spinFreeEnergy β) 0| / 2 * (1 / Real.sqrt n) ≤
        |deriv (spinFreeEnergy β) x| := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((β + 2) / (β - 2))
  apply Filter.eventually_atTop.mpr
  refine ⟨max 2 N, fun n hn x hx => spinFreeEnergy_left_slope_lower hβ ?_ ?_ hx⟩
  · exact (le_max_left _ _).trans hn
  · have hnn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h := (div_le_iff₀ (sub_pos.mpr hβ)).mp (hN.trans hnn)
    linarith only [h]
theorem freeEnergy_eq (β : ℝ) : DaviesMFHeis.fBeta β = spinFreeEnergy β := by
  funext x
  simp [DaviesMFHeis.fBeta, spinFreeEnergy, neg_div]

end DaviesPortAux

open DaviesPortAux

theorem solution (β : ℝ) (hβ : 2 < β) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ RLeft2 β n,
      1 / 2 * |iteratedDeriv 2 (fBeta β) 0| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        |deriv (fBeta β) x| := by
  rw [freeEnergy_eq]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_spinFreeEnergy_left_slope_lower hβ)
  refine ⟨N, fun n hn x hx => ?_⟩
  have he : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]
  rw [RLeft2, xInfl, he] at hx
  rw [he, one_div_mul_eq_div]
  exact hN n hn x hx
