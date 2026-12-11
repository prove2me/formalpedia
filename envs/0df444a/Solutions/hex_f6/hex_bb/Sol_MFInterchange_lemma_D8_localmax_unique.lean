-- Prove2me | solution 1 for MFInterchange.lemma_D8_localmax_unique
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:13:30.387468+00:00
-- url     : https://prove2.me/submissions/868a7656-5e91-4da1-af5b-316cf535f755

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_f5.hex_4a.Thm_MFInterchange_corollary_C_7

open Matrix Filter Topology

namespace D8UniqAux
open MFInterchange

/-- `k(r) = log r − β (r − 1)/(r + D − 1)`; its zeros on `r > 1` are the solutions of
`β_d(r) = β`. -/
noncomputable def kf (D β : ℝ) (r : ℝ) : ℝ := Real.log r - β * ((r - 1) / (r + D - 1))

theorem kf_hasDeriv (D β r : ℝ) (hD : 1 ≤ D) (hr : 0 < r) :
    HasDerivAt (kf D β) (r⁻¹ - β * ((1 * (r + D - 1) - (r - 1) * 1) / (r + D - 1) ^ 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r - 1) 1 r := (hasDerivAt_id r).sub_const 1
  have h2 : HasDerivAt (fun r : ℝ => r + D - 1) 1 r := by
    simpa using ((hasDerivAt_id r).add_const D).sub_const 1
  have h3 := (h1.div h2 (by linarith)).const_mul β
  exact (Real.hasDerivAt_log hr.ne').sub h3

theorem kf_cont (D β a b : ℝ) (hD : 1 ≤ D) (ha : 0 < a) : ContinuousOn (kf D β) (Set.Icc a b) :=
  fun x hx => (kf_hasDeriv D β x hD (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

theorem kf_crit (D β a b : ℝ) (hD : 1 ≤ D) (ha : 0 < a) (hab : a < b)
    (he : kf D β a = kf D β b) : ∃ c ∈ Set.Ioo a b, (c + D - 1) ^ 2 = β * D * c := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hab (kf_cont D β a b hD ha) he
  have hc0 : 0 < c := ha.trans hc.1
  rw [(kf_hasDeriv D β c hD hc0).deriv] at hd
  refine ⟨c, hc, ?_⟩
  have hp : 0 < c + D - 1 := by linarith
  field_simp at hd
  nlinarith [hd]

theorem kf_one (D β : ℝ) : kf D β 1 = 0 := by simp [kf]

/-- For `β > D ≥ 1`, `k` has at most one zero on `r > 1`. -/
theorem kf_root_unique (D β : ℝ) (hD : 1 ≤ D) (hβ : D < β) (r1 r2 : ℝ) (h1 : 1 < r1)
    (h2 : 1 < r2) (hk1 : kf D β r1 = 0) (hk2 : kf D β r2 = 0) : r1 = r2 := by
  by_contra hne
  wlog hlt : r1 < r2 generalizing r1 r2
  · exact this r2 r1 h2 h1 hk2 hk1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨c1, hc1, e1⟩ := kf_crit D β 1 r1 hD one_pos h1 (by rw [kf_one, hk1])
  obtain ⟨c2, hc2, e2⟩ := kf_crit D β r1 r2 hD (by linarith) hlt (by rw [hk1, hk2])
  have hc12 : c1 < c2 := hc1.2.trans hc2.1
  have hs : c1 + c2 = β * D - 2 * (D - 1) := by
    have : (c1 - c2) * (c1 + c2 + 2 * (D - 1) - β * D) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by linarith)
    · linarith
  have hp : c1 * c2 = (D - 1) ^ 2 := by linear_combination -e1 + c1 * hs
  have hpos : 0 < (c1 - 1) * (c2 - 1) := mul_pos (by linarith [hc1.1]) (by linarith [hc1.1])
  have : (c1 - 1) * (c2 - 1) = D * (D - β) := by linear_combination hp - hs
  have : D * (D - β) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

theorem βd_eq_kf (d : ℕ) (β r : ℝ) (hd : 1 ≤ d) (hr : 1 < r) (h : β = βd d r) :
    kf d β r = 0 := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r + d - 1 := by linarith
  simp only [kf, h, βd]
  field_simp
  ring


theorem sum_ite0 {d : ℕ} (hd : 1 ≤ d) (A B : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) = 0 then A else B) = A + ((d : ℝ) - 1) * B := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp

theorem Fβ_cont (d : ℕ) (β : ℝ) : Continuous (Fβ (d := d) β) := by
  unfold Fβ entropy
  have : Continuous fun x : Fin d → ℝ => ∑ i, Real.negMulLog (x i) :=
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)
  fun_prop

theorem hasDeriv_line {d : ℕ} (β : ℝ) (x v : Fin d → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < x i + t * v i) :
    HasDerivAt (fun s => Fβ β (x + s • v))
      (∑ i, (β * (x i + t * v i) - Real.log (x i + t * v i) - 1) * v i) t := by
  have e : (fun s => Fβ β (x + s • v)) = fun s => β / 2 * ∑ i, (x i + s * v i) ^ 2 +
      ∑ i, Real.negMulLog (x i + s * v i) := by
    funext s; simp [Fβ, entropy]
  rw [e]
  have hlin : ∀ i, HasDerivAt (fun s => x i + s * v i) (v i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  have h1 : HasDerivAt (fun s => ∑ i, (x i + s * v i) ^ 2)
      (∑ i, 2 * (x i + t * v i) * v i) t := by
    have hi : ∀ i, HasDerivAt (fun s => (x i + s * v i) ^ 2) (2 * (x i + t * v i) * v i) t :=
      fun i => by
        have := (hlin i).fun_pow 2
        simpa using this
    exact HasDerivAt.fun_sum (fun i _ => hi i)
  have h2 : HasDerivAt (fun s => ∑ i, Real.negMulLog (x i + s * v i))
      (∑ i, (-Real.log (x i + t * v i) - 1) * v i) t := by
    have hi : ∀ i, HasDerivAt (fun s => Real.negMulLog (x i + s * v i))
        ((-Real.log (x i + t * v i) - 1) * v i) t := fun i => by
      have hn := Real.hasDerivAt_negMulLog (hpos i).ne'
      exact hn.comp t (hlin i)
    exact HasDerivAt.fun_sum (fun i _ => hi i)
  refine ((h1.const_mul (β / 2)).add h2).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The direction `v = (D − 1, −1, …, −1)`. -/
noncomputable def vdir (d : ℕ) : Fin d → ℝ := fun i => if (i : ℕ) = 0 then (d : ℝ) - 1 else -1

theorem line_coord {d : ℕ} (t : ℝ) (i : Fin d) :
    unif d i + t * vdir d i =
      if (i : ℕ) = 0 then 1 / (d : ℝ) + t * ((d : ℝ) - 1) else 1 / (d : ℝ) - t := by
  simp only [unif, vdir]; split_ifs <;> ring

theorem line_mem {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (d : ℝ)) :
    unif d + t • vdir d ∈ orderedSimplex d := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : ∀ i, (unif d + t • vdir d) i = unif d i + t * vdir d i := fun i => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hc, hc, line_coord, line_coord]
    by_cases hj : (j : ℕ) = 0
    · have : (i : ℕ) = 0 := by have := Fin.le_def.mp hij; omega
      simp [hj, this]
    · simp only [hj, if_false]
      split_ifs
      · nlinarith
      · exact le_rfl
  · intro i
    rw [hc, line_coord]
    split_ifs
    · have : 0 < 1 / (d : ℝ) := by positivity
      nlinarith
    · linarith
  · simp only [hc, line_coord]
    rw [sum_ite0 hd]
    field_simp
    ring

theorem line_deriv_pos {d : ℕ} (hd : 2 ≤ d) (β : ℝ) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1 / (d : ℝ) - 1 / β) (hβ : (d : ℝ) < β) :
    0 < ∑ i, (β * (unif d i + t * vdir d i) - Real.log (unif d i + t * vdir d i) - 1) *
      vdir d i := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set a := 1 / (d : ℝ) + t * ((d : ℝ) - 1)
  set b := 1 / (d : ℝ) - t
  have hβpos : 0 < β := by linarith
  have hbβ : 1 / β < b := by simp only [b]; linarith
  have hb : 0 < b := lt_trans (by positivity) hbβ
  have hab : b < a := by simp only [a, b]; nlinarith
  have ha : 0 < a := hb.trans hab
  have e : ∀ i : Fin d, (β * (unif d i + t * vdir d i) - Real.log (unif d i + t * vdir d i) - 1) *
      vdir d i = if (i : ℕ) = 0 then (β * a - Real.log a - 1) * ((d : ℝ) - 1)
        else (β * b - Real.log b - 1) * (-1) := by
    intro i
    rw [line_coord]
    simp only [vdir]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun i _ => e i, sum_ite0 (by omega)]
  have hlog : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hq : a / b - 1 < β * (a - b) := by
    have h1 : a / b - 1 = (a - b) * (1 / b) := by field_simp
    rw [h1, mul_comm β]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    rw [div_lt_iff₀ hb]
    rw [div_lt_iff₀ hβpos] at hbβ
    linarith
  have : 0 < (d : ℝ) - 1 := by linarith
  nlinarith

theorem unif_not_max (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : (d : ℝ) < β) :
    unif d ∉ localMaxSet d β := by
  rintro ⟨_, hmax⟩
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβpos : 0 < β := by linarith
  set t0 := 1 / (d : ℝ) - 1 / β
  have ht0 : 0 < t0 := by
    simp only [t0]
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by linarith) hβ
  have hb' : 0 < 1 / β := by positivity
  have ht0' : t0 ≤ 1 / (d : ℝ) := by simp only [t0]; linarith
  let h : ℝ → ℝ := fun s => Fβ β (unif d + s • vdir d)
  have hmono : StrictMonoOn h (Set.Icc 0 t0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t0)
    · exact ((Fβ_cont d β).comp (by fun_prop)).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      have hpos : ∀ i, 0 < unif d i + s * vdir d i := by
        have := line_deriv_pos hd β s hs.1 hs.2 hβ
        intro i
        rw [line_coord]
        have : 0 < 1 / (d : ℝ) := by positivity
        have : 0 < 1 / β := by positivity
        split_ifs
        · nlinarith [hs.1]
        · linarith [hs.2]
      rw [(hasDeriv_line β (unif d) (vdir d) s hpos).deriv]
      exact line_deriv_pos hd β s hs.1 hs.2 hβ
  have htend : Tendsto (fun s : ℝ => unif d + s • vdir d) (𝓝[>] 0)
      (𝓝[orderedSimplex d] (unif d)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous (fun s : ℝ => unif d + s • vdir d) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
      exact line_mem (by omega) s hs.1.le (hs.2.le.trans ht0')
  have h1 := htend.eventually hmax
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 t0 := Ioo_mem_nhdsGT ht0
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  have := hmono ⟨le_rfl, ht0.le⟩ ⟨hs2.1.le, hs2.2.le⟩ hs2.1
  simp only [h, zero_smul, add_zero] at this
  linarith

end D8UniqAux

namespace D8UniqAux
open MFInterchange

theorem βmin_le (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 1 < r) : βmin d ≤ βd d r := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (1 : ℝ) < s := hs
  simp only [βd]
  apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg hs'.le)

end D8UniqAux

open MFInterchange D8UniqAux

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hreg : β < βmin d ∨ (d : ℝ) < β) (p q : Fin d → ℝ)
    (hp : p ∈ localMaxSet d β) (hq : q ∈ localMaxSet d β) : p = q := by
  have key : ∀ x ∈ localMaxSet d β, x ≠ unif d → ∃ r : ℝ, 1 < r ∧ β = βd d r ∧ x = xr d r :=
    fun x hx hne => corollary_C_7 d (by omega) β hβ x hx hne
  rcases hreg with h | h
  · have hu : ∀ x ∈ localMaxSet d β, x = unif d := by
      intro x hx
      by_contra hne
      obtain ⟨r, hr, hβr, -⟩ := key x hx hne
      have := βmin_le d (by omega) r hr
      linarith
    rw [hu p hp, hu q hq]
  · have hu := unif_not_max d (by omega) β h
    have hpne : p ≠ unif d := fun e => hu (e ▸ hp)
    have hqne : q ≠ unif d := fun e => hu (e ▸ hq)
    obtain ⟨r1, hr1, hβ1, rfl⟩ := key p hp hpne
    obtain ⟨r2, hr2, hβ2, rfl⟩ := key q hq hqne
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    rw [kf_root_unique d β hD h r1 r2 hr1 hr2 (βd_eq_kf d β r1 (by omega) hr1 hβ1)
      (βd_eq_kf d β r2 (by omega) hr2 hβ2)]
