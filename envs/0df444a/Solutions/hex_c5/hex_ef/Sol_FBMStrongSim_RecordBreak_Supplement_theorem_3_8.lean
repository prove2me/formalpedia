-- Prove2me | solution 1 for FBMStrongSim.RecordBreak.Supplement.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:30.231997+00:00
-- url     : https://prove2.me/submissions/1e7a2a2b-aba2-4886-b4af-ebb30a209d3d

import Mathlib
import Definitions.hex_ed.hex_49.Def_FBMStrongSim_RecordBreak_Supplement_HolderModel

open FBMStrongSim
open FBMStrongSim.RecordBreak
open FBMStrongSim.RecordBreak.Supplement

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Theorem 3.8 (p.13), with the same lastRecord as the published goal. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H alpha delta rho : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1)
    (ha : 1 / 2 < alpha) (haH : alpha < H) (hd : 0 < delta) (hdHa : delta < H - alpha)
    (hrho : 0 < rho) {B : ℝ → Ω → ℝ} (hB : IsFBM H B P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t ω) (Set.Icc 0 1)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, lastRecord rho H delta (fun s => B s ω) < n →
      HolderBound alpha
        (rho * (2 : ℝ) ^ (2 - alpha) * (2 : ℝ) ^ (-(H - alpha - delta) * ((n : ℝ) + 1)) /
          (1 - (2 : ℝ) ^ (-(H - alpha - delta))))
        (fun t => B t ω - interp (fun s => B s ω) n t) := by
          suffices main : ∀ x : ℝ → ℝ, ContinuousOn x (Set.Icc 0 1) → ∀ n : ℕ, lastRecord rho H delta x < n →
              HolderBound alpha (rho * (2 : ℝ) ^ (2 - alpha) * (2 : ℝ) ^ (-(H - alpha - delta) * ((n : ℝ) + 1)) /
                  (1 - (2 : ℝ) ^ (-(H - alpha - delta)))) (fun t => x t - interp x n t) by
            filter_upwards [hcont] with ω hω
            exact main _ hω
          intro x hx n hn
          clear hB hcont hH hd
          have L37 : ∀ k : ℕ, 1 ≤ k → HolderBound alpha ((2 : ℝ) ^ (alpha * ((k : ℝ) - 1) + 2) * maxDisp x k)
              (fun t => interp x k t - interp x (k - 1) t) := by
                intro k hk
                have ha : (0:ℝ) < alpha := by linarith
                have ha1 : alpha ≤ 1 := by linarith
                clear hn hx hdHa hrho haH hH1
                have key : ∀ (n m : ℕ) (t : ℝ), m < 2 ^ n → (m : ℝ) / 2 ^ n ≤ t → t ≤ ((m : ℝ) + 1) / 2 ^ n →
                    interp x n t = x (dyadic n m) + ((2 : ℝ) ^ n * t - m) * (x (dyadic n (m + 1)) - x (dyadic n m)) := by
                  intro n m t hm h1 h2
                  have hpos : (0 : ℝ) < 2 ^ n := by positivity
                  have e1 : (m : ℝ) ≤ 2 ^ n * t := by rw [div_le_iff₀ hpos] at h1; linarith
                  have e2 : 2 ^ n * t ≤ (m : ℝ) + 1 := by rw [le_div_iff₀ hpos] at h2; linarith
                  have hnn : (0:ℝ) ≤ 2 ^ n * t := le_trans (Nat.cast_nonneg m) e1
                  have hfl : m ≤ ⌊(2 : ℝ) ^ n * t⌋₊ := Nat.le_floor e1
                  have hfl2 : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ m + 1 := Nat.floor_le_of_le (by push_cast; exact e2)
                  unfold interp
                  simp only
                  rcases Nat.lt_or_ge ⌊(2 : ℝ) ^ n * t⌋₊ (m+1) with h | h
                  · have hf : ⌊(2:ℝ)^n*t⌋₊ = m := by omega
                    rw [hf, min_eq_left (by omega)]
                  · have hf : ⌊(2:ℝ)^n*t⌋₊ = m + 1 := by omega
                    have ht : (2:ℝ)^n * t = m + 1 := by
                      have := Nat.floor_le hnn
                      rw [hf] at this; push_cast at this; linarith
                    rw [hf]
                    rcases Nat.lt_or_ge (m+1) (2^n) with h' | h'
                    · rw [min_eq_left (by omega), ht]; push_cast; ring
                    · have h3 : 2^n - 1 = m := by omega
                      rw [min_eq_right (by omega), h3]
                have grid : ∀ (n m : ℕ), m ≤ 2 ^ n → interp x n (dyadic n m) = x (dyadic n m) := by
                  intro n m hm
                  have hpos : (0 : ℝ) < 2 ^ n := by positivity
                  have hc : (2:ℝ)^n * dyadic n m = m := by unfold dyadic; field_simp
                  rcases Nat.lt_or_ge m (2^n) with h | h
                  · rw [key n m _ h (by unfold dyadic; exact le_refl _) (by unfold dyadic; gcongr; linarith), hc]
                    ring
                  · have hm' : m = 2^n := le_antisymm hm h
                    have h1 : 1 ≤ m := by rw [hm']; exact Nat.one_le_two_pow
                    have hcast : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by push_cast [h1]; ring
                    have := key n (m-1) (dyadic n m) (by omega)
                      (by unfold dyadic; rw [hcast]; gcongr; linarith)
                      (by unfold dyadic; rw [hcast]; ring_nf; exact le_refl _)
                    rw [this, Nat.sub_add_cancel h1, hc, hcast]
                    ring
                obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
                simp only [Nat.add_sub_cancel]
                have hc2 : (2:ℝ)^(n+1) = 2 * 2^n := by ring
                have hpn : (0:ℝ) < 2^n := by positivity
                -- grid values
                have gval : ∀ m : ℕ, m ≤ 2 ^ (n+1) →
                    |interp x (n+1) (dyadic (n+1) m) - interp x n (dyadic (n+1) m)| ≤ maxDisp x (n+1) := by
                  intro m hm
                  have hM0 : 0 ≤ maxDisp x (n+1) := by
                    unfold maxDisp
                    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |disp x (n+1) j|) (Finset.mem_range.2 (Nat.two_pow_pos _)))
                  rw [grid (n+1) m hm]
                  rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩
                  · have hp : p ≤ 2^n := by rw [pow_succ] at hm; omega
                    have hd : dyadic (n+1) (2*p) = dyadic n p := by
                      unfold dyadic; push_cast; field_simp; ring
                    rw [hd, grid n p hp]; simpa using hM0
                  · have hp : p < 2^n := by rw [pow_succ] at hm; omega
                    have hd : (2:ℝ)^n * dyadic (n+1) (2*p+1) - p = 1/2 := by
                      unfold dyadic; push_cast; field_simp; ring
                    rw [key n p _ hp (by unfold dyadic; push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; ring_nf; nlinarith)
                      (by unfold dyadic; push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; ring_nf; nlinarith), hd]
                    have : x (dyadic (n + 1) (2 * p + 1)) - (x (dyadic n p) + 1 / 2 * (x (dyadic n (p + 1)) - x (dyadic n p))) = disp x (n+1) p := by
                      unfold disp; simp only [Nat.add_sub_cancel]; ring
                    rw [this]
                    unfold maxDisp
                    exact Finset.le_sup' (fun j => |disp x (n+1) j|) (by simp only [Nat.add_sub_cancel]; exact Finset.mem_range.2 hp)
                have piece : ∀ m : ℕ, m < 2 ^ (n+1) → ∀ t : ℝ, (m:ℝ) / 2^(n+1) ≤ t → t ≤ ((m:ℝ)+1) / 2^(n+1) →
                    interp x (n+1) t - interp x n t =
                      (interp x (n+1) (dyadic (n+1) m) - interp x n (dyadic (n+1) m)) +
                      ((2:ℝ)^(n+1) * t - m) * ((interp x (n+1) (dyadic (n+1) (m+1)) - interp x n (dyadic (n+1) (m+1)))
                        - (interp x (n+1) (dyadic (n+1) m) - interp x n (dyadic (n+1) m))) := by
                  intro m hm t h1 h2
                  set p := m / 2 with hpdef
                  have hp1 : 2 * p ≤ m := by omega
                  have hp2 : m + 1 ≤ 2 * p + 2 := by omega
                  have hp : p < 2 ^ n := by rw [pow_succ] at hm; omega
                  have hp1' : 2 * (p:ℝ) ≤ m := by exact_mod_cast hp1
                  have hp2' : (m:ℝ) + 1 ≤ 2 * p + 2 := by exact_mod_cast hp2
                  have inP : ∀ t' : ℝ, (m:ℝ) / 2^(n+1) ≤ t' → t' ≤ ((m:ℝ)+1) / 2^(n+1) →
                      (p:ℝ) / 2^n ≤ t' ∧ t' ≤ ((p:ℝ)+1) / 2^n := by
                    intro t' h1 h2
                    rw [hc2] at h1 h2
                    constructor
                    · refine le_trans ?_ h1
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                    · refine le_trans h2 ?_
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                  have haL : (m:ℝ) / 2^(n+1) ≤ dyadic (n+1) m := by unfold dyadic; exact le_refl _
                  have haR : dyadic (n+1) m ≤ ((m:ℝ)+1) / 2^(n+1) := by unfold dyadic; gcongr; linarith
                  have hbL : (m:ℝ) / 2^(n+1) ≤ dyadic (n+1) (m+1) := by unfold dyadic; push_cast; gcongr; linarith
                  have hbR : dyadic (n+1) (m+1) ≤ ((m:ℝ)+1) / 2^(n+1) := by unfold dyadic; push_cast; exact le_refl _
                  rw [key (n+1) m t hm h1 h2, key (n+1) m _ hm haL haR, key (n+1) m _ hm hbL hbR,
                    key n p t hp (inP t h1 h2).1 (inP t h1 h2).2,
                    key n p _ hp (inP _ haL haR).1 (inP _ haL haR).2,
                    key n p _ hp (inP _ hbL hbR).1 (inP _ hbL hbR).2]
                  have ea : (2:ℝ)^(n+1) * dyadic (n+1) m = m := by unfold dyadic; field_simp
                  have eb : (2:ℝ)^(n+1) * dyadic (n+1) (m+1) = m + 1 := by unfold dyadic; push_cast; field_simp
                  have ea' : (2:ℝ)^n * dyadic (n+1) m = m / 2 := by unfold dyadic; rw [hc2]; field_simp
                  have eb' : (2:ℝ)^n * dyadic (n+1) (m+1) = (m + 1) / 2 := by unfold dyadic; push_cast; rw [hc2]; field_simp
                  have et : (2:ℝ)^(n+1) * t = 2 * (2^n * t) := by rw [hc2]; ring
                  rw [ea, eb, ea', eb', et]
                  ring
                have locate : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ m : ℕ, m < 2 ^ (n+1) ∧ (m:ℝ) / 2^(n+1) ≤ t ∧ t ≤ ((m:ℝ)+1) / 2^(n+1) := by
                  intro t h0 h1
                  have hcpos : (0:ℝ) < 2^(n+1) := by positivity
                  have hnn : (0:ℝ) ≤ 2^(n+1) * t := by positivity
                  rcases Nat.lt_or_ge ⌊(2:ℝ)^(n+1) * t⌋₊ (2^(n+1)) with h | h
                  · refine ⟨_, h, ?_, ?_⟩
                    · rw [div_le_iff₀ hcpos]; have := Nat.floor_le hnn; linarith
                    · rw [le_div_iff₀ hcpos]; have := (Nat.lt_floor_add_one ((2:ℝ)^(n+1) * t)).le; linarith
                  · have h1' : (1:ℕ) ≤ 2^(n+1) := Nat.one_le_two_pow
                    have hge : (2:ℝ)^(n+1) ≤ 2^(n+1)*t := le_trans (by exact_mod_cast h) (Nat.floor_le hnn)
                    refine ⟨2^(n+1) - 1, by omega, ?_, ?_⟩
                    · push_cast [h1']; rw [div_le_iff₀ hcpos]; nlinarith
                    · push_cast [h1']; rw [le_div_iff₀ hcpos]; nlinarith
                have hM0 : 0 ≤ maxDisp x (n+1) := by
                  unfold maxDisp
                  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |disp x (n+1) j|) (Finset.mem_range.2 (Nat.two_pow_pos _)))
                have hcpos : (0:ℝ) < 2^(n+1) := by positivity
                have mem1 : ∀ m : ℕ, m < 2 ^ (n+1) → m + 1 ≤ 2 ^ (n+1) := fun m hm => hm
                have absF : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |interp x (n+1) t - interp x n t| ≤ maxDisp x (n+1) := by
                  intro t h0 h1
                  obtain ⟨m, hm, hl, hr⟩ := locate t h0 h1
                  rw [piece m hm t hl hr]
                  have ga := gval m hm.le
                  have gb := gval (m+1) (mem1 m hm)
                  have l0 : 0 ≤ (2:ℝ)^(n+1) * t - m := by rw [div_le_iff₀ hcpos] at hl; linarith
                  have l1 : (2:ℝ)^(n+1) * t - m ≤ 1 := by rw [le_div_iff₀ hcpos] at hr; linarith
                  rw [abs_le] at ga gb ⊢
                  constructor <;> nlinarith
                have lipP : ∀ m : ℕ, m < 2 ^ (n+1) → ∀ s t : ℝ, (m:ℝ) / 2^(n+1) ≤ s → s ≤ t → t ≤ ((m:ℝ)+1) / 2^(n+1) →
                    |(interp x (n+1) t - interp x n t) - (interp x (n+1) s - interp x n s)|
                      ≤ 2 * maxDisp x (n+1) * ((2:ℝ)^(n+1) * (t - s)) := by
                  intro m hm s t hs hst ht
                  rw [piece m hm t (hs.trans hst) ht, piece m hm s hs (hst.trans ht)]
                  have ga := gval m hm.le
                  have gb := gval (m+1) (mem1 m hm)
                  have hd : 0 ≤ (2:ℝ)^(n+1) * (t - s) := by have : 0 ≤ t - s := by linarith
                                                            positivity
                  have e : ∀ A B : ℝ, A + ((2:ℝ)^(n+1) * t - m) * (B - A) - (A + ((2:ℝ)^(n+1) * s - m) * (B - A))
                      = ((2:ℝ)^(n+1) * (t - s)) * (B - A) := by intro A B; ring
                  rw [e, abs_mul, abs_of_nonneg hd]
                  have : |interp x (n + 1) (dyadic (n + 1) (m + 1)) - interp x n (dyadic (n + 1) (m + 1)) -
                      (interp x (n + 1) (dyadic (n + 1) m) - interp x n (dyadic (n + 1) m))| ≤ 2 * maxDisp x (n+1) := by
                    refine (abs_sub _ _).trans ?_; linarith
                  nlinarith
                unfold HolderBound
                intro s hs t ht hst
                simp only [Real.norm_eq_abs]
                set u := (2:ℝ)^(n+1) * (t - s) with hu
                have hupos : 0 < u := by have : 0 < t - s := by linarith
                                         positivity
                have step1 : |(interp x (n+1) t - interp x n t) - (interp x (n+1) s - interp x n s)|
                    ≤ 2 * maxDisp x (n+1) * u ^ alpha := by
                  rcases le_or_gt 1 u with hu1 | hu1
                  · have := Real.one_le_rpow hu1 ha.le
                    have := absF t ht.1 ht.2
                    have := absF s hs.1 hs.2
                    refine (abs_sub _ _).trans ?_
                    nlinarith
                  · have hle : u ≤ u ^ alpha := by
                      have := Real.rpow_le_rpow_of_exponent_ge hupos hu1.le ha1
                      simpa using this
                    suffices h : |(interp x (n+1) t - interp x n t) - (interp x (n+1) s - interp x n s)|
                        ≤ 2 * maxDisp x (n+1) * u by nlinarith
                    obtain ⟨m, hm, hl, hr⟩ := locate s hs.1 hs.2
                    rcases le_or_gt t (((m:ℝ)+1) / 2^(n+1)) with htr | htr
                    · exact lipP m hm s t hl hst.le htr
                    · have hm1 : m + 1 < 2 ^ (n+1) := by
                        rw [div_lt_iff₀ hcpos] at htr
                        have : ((m + 1 : ℕ) : ℝ) < ((2 ^ (n+1) : ℕ) : ℝ) := by push_cast; nlinarith [ht.2]
                        exact_mod_cast this
                      have hgt : t ≤ (((m+1 : ℕ) : ℝ) + 1) / 2^(n+1) := by
                        push_cast
                        rw [le_div_iff₀ hcpos]; rw [le_div_iff₀ hcpos] at hr; nlinarith
                      have h1 := lipP m hm s (((m:ℝ)+1) / 2^(n+1)) hl hr le_rfl
                      have h2 := lipP (m+1) hm1 (((m:ℝ)+1) / 2^(n+1)) t (by push_cast; exact le_rfl) htr.le hgt
                      have := abs_sub_le ((interp x (n+1) t - interp x n t))
                        (interp x (n+1) (((m:ℝ)+1) / 2^(n+1)) - interp x n (((m:ℝ)+1) / 2^(n+1)))
                        (interp x (n+1) s - interp x n s)
                      have e : 2 * maxDisp x (n + 1) * (2 ^ (n + 1) * (t - (↑m + 1) / 2 ^ (n + 1))) +
                          2 * maxDisp x (n + 1) * (2 ^ (n + 1) * ((↑m + 1) / 2 ^ (n + 1) - s)) = 2 * maxDisp x (n+1) * u := by
                        rw [hu]; ring
                      linarith
                have step2 : 2 * maxDisp x (n+1) * u ^ alpha
                    ≤ (2:ℝ) ^ (alpha * (((n + 1 : ℕ) : ℝ) - 1) + 2) * maxDisp x (n+1) * (t - s) ^ alpha := by
                  have hts : 0 ≤ t - s := by linarith
                  have e1 : u ^ alpha = (2:ℝ) ^ (((n:ℝ)+1) * alpha) * (t - s) ^ alpha := by
                    rw [hu, Real.mul_rpow (by positivity) hts, Real.rpow_mul (by norm_num)]
                    congr 2
                    rw [← Real.rpow_natCast]; push_cast; ring_nf
                  rw [e1]
                  have e2 : 2 * (2:ℝ) ^ (((n:ℝ)+1) * alpha) = (2:ℝ) ^ (1 + ((n:ℝ)+1) * alpha) := by
                    rw [Real.rpow_add (by norm_num), Real.rpow_one]
                  have e3 : (2:ℝ) ^ (1 + ((n:ℝ)+1) * alpha) ≤ (2:ℝ) ^ (alpha * (((n + 1 : ℕ) : ℝ) - 1) + 2) := by
                    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    push_cast; nlinarith
                  have hp : 0 ≤ maxDisp x (n+1) * (t - s) ^ alpha := mul_nonneg hM0 (Real.rpow_nonneg hts _)
                  calc 2 * maxDisp x (n+1) * ((2:ℝ) ^ (((n:ℝ)+1) * alpha) * (t - s) ^ alpha)
                      = (2 * (2:ℝ) ^ (((n:ℝ)+1) * alpha)) * (maxDisp x (n+1) * (t - s) ^ alpha) := by ring
                    _ ≤ (2:ℝ) ^ (alpha * (((n + 1 : ℕ) : ℝ) - 1) + 2) * (maxDisp x (n+1) * (t - s) ^ alpha) := by
                      rw [e2]; exact mul_le_mul_of_nonneg_right e3 hp
                    _ = _ := by ring
                exact step1.trans step2

          set c := H - alpha - delta with hc
          have hc0 : 0 < c := by linarith
          set r : ℝ := (2:ℝ) ^ (-c) with hr
          have hr0 : 0 < r := by positivity
          have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
          set A : ℝ := rho * (2:ℝ) ^ (2 - alpha) with hA
          have hA0 : 0 < A := by positivity
          have hnonrec : ∀ k : ℕ, n < k → maxDisp x k < rho * ell H delta k := by
            intro k hk
            by_contra hcon
            push_neg at hcon
            have hrec : IsRecord rho H delta x k := ⟨by omega, hcon⟩
            have h1 : ((k:ℕ) : ℕ∞) ≤ lastRecord rho H delta x := by
              unfold lastRecord
              exact le_iSup₂ (f := fun (k : ℕ) (_ : IsRecord rho H delta x k) => (k : ℕ∞)) k hrec
            have h2 : ((k:ℕ):ℕ∞) < (n:ℕ∞) := lt_of_le_of_lt h1 hn
            have := ENat.coe_lt_coe.mp h2
            omega
          have levelC : ∀ k : ℕ, n < k → (2 : ℝ) ^ (alpha * ((k : ℝ) - 1) + 2) * maxDisp x k ≤ A * r ^ k := by
            intro k hk
            have hlt := hnonrec k hk
            have e : A * r ^ k = (2 : ℝ) ^ (alpha * ((k : ℝ) - 1) + 2) * (rho * ell H delta k) := by
              simp only [hA, hr, ell]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              have : (2:ℝ) ^ (alpha * ((k : ℝ) - 1) + 2) * (rho * (2:ℝ) ^ (-(H - delta) * k))
                  = rho * ((2:ℝ) ^ (alpha * ((k : ℝ) - 1) + 2) * (2:ℝ) ^ (-(H - delta) * k)) := by ring
              rw [this, ← Real.rpow_add (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
              congr 2
              simp only [hc]; ring
            rw [e]
            exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
          have tele : ∀ K : ℕ, n ≤ K → ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, s < t →
              |(interp x K t - interp x n t) - (interp x K s - interp x n s)|
                ≤ A * ((r ^ (n+1) - r ^ (K+1)) / (1 - r)) * (t - s) ^ alpha := by
            intro K hK
            induction K, hK using Nat.le_induction with
            | base => intro s hs t ht hst; simp
            | succ K hK ih =>
              intro s hs t ht hst
              have h1 := ih s hs t ht hst
              have h2 := L37 (K+1) (by omega) s hs t ht hst
              simp only [Real.norm_eq_abs, Nat.add_sub_cancel] at h2
              have h3 := levelC (K+1) (by omega)
              have hp : 0 ≤ (t - s) ^ alpha := Real.rpow_nonneg (by linarith [hst]) _
              have h4 : |interp x (K+1) t - interp x K t - (interp x (K+1) s - interp x K s)|
                  ≤ A * r ^ (K+1) * (t - s) ^ alpha :=
                h2.trans (mul_le_mul_of_nonneg_right h3 hp)
              have e : A * ((r ^ (n+1) - r ^ (K+1+1)) / (1 - r))
                  = A * ((r ^ (n+1) - r ^ (K+1)) / (1 - r)) + A * r ^ (K+1) := by
                have : (1 - r) ≠ 0 := by linarith
                field_simp; ring
              rw [e, add_mul]
              calc _ = |((interp x K t - interp x n t) - (interp x K s - interp x n s))
                      + (interp x (K+1) t - interp x K t - (interp x (K+1) s - interp x K s))| := by
                    congr 1; ring
                _ ≤ _ := abs_add_le _ _
                _ ≤ _ := add_le_add h1 h4
          have conv : ∀ t ∈ Set.Icc (0:ℝ) 1,
              Filter.Tendsto (fun K : ℕ => interp x K t) Filter.atTop (nhds (x t)) := by
            intro t ht
            rw [Metric.tendsto_atTop]
            intro ε hε
            have hct := hx t ht
            rw [Metric.continuousWithinAt_iff] at hct
            obtain ⟨η, hη, hη'⟩ := hct (ε/2) (by linarith)
            obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1/2:ℝ) < 1)
            refine ⟨N, fun K hK => ?_⟩
            have hpow : (0:ℝ) < 2 ^ K := by positivity
            have hsmall : 1 / (2:ℝ) ^ K < η := by
              have h1 : (1/2:ℝ) ^ K ≤ (1/2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
              rw [one_div_pow] at h1
              linarith
            have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
            obtain ⟨i, hi⟩ : ∃ i : ℕ, i = min ⌊(2:ℝ) ^ K * t⌋₊ (2 ^ K - 1) := ⟨_, rfl⟩
            have hinterp : interp x K t
                = x (dyadic K i) + ((2:ℝ) ^ K * t - i) * (x (dyadic K (i+1)) - x (dyadic K i)) := by
              simp only [interp]; rw [← hi]
            have hi1 : (i:ℝ) ≤ 2 ^ K * t := by
              have : i ≤ ⌊(2:ℝ) ^ K * t⌋₊ := hi ▸ min_le_left _ _
              exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le (mul_nonneg (by positivity) ht.1))
            have hi2 : 2 ^ K * t ≤ (i:ℝ) + 1 := by
              rcases le_total ⌊(2:ℝ) ^ K * t⌋₊ (2 ^ K - 1) with h | h
              · rw [hi, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
              · rw [hi, min_eq_right h]
                push_cast [Nat.cast_sub h2K]
                have : (2:ℝ) ^ K * t ≤ 2 ^ K := mul_le_of_le_one_right (by positivity) ht.2
                linarith
            have hi3 : i + 1 ≤ 2 ^ K := by
              have : i ≤ 2 ^ K - 1 := hi ▸ min_le_right _ _
              have h2 := Nat.sub_add_cancel h2K
              omega
            have hi3' : (i:ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast hi3
            have hd1 : dyadic K i = (i:ℝ) / 2 ^ K := rfl
            have hd2 : dyadic K (i+1) = ((i:ℝ) + 1) / 2 ^ K := by simp [dyadic]
            have ha_mem : dyadic K i ∈ Set.Icc (0:ℝ) 1 := by
              rw [hd1, Set.mem_Icc]; constructor
              · positivity
              · rw [div_le_one hpow]; linarith
            have hb_mem : dyadic K (i+1) ∈ Set.Icc (0:ℝ) 1 := by
              rw [hd2, Set.mem_Icc]; constructor
              · positivity
              · rw [div_le_one hpow]; exact hi3'
            have e1 : t - (i:ℝ) / 2 ^ K = ((2:ℝ) ^ K * t - i) / 2 ^ K := by field_simp
            have e2 : ((i:ℝ) + 1) / 2 ^ K - t = ((i:ℝ) + 1 - 2 ^ K * t) / 2 ^ K := by field_simp
            have hda : dist (dyadic K i) t < η := by
              rw [Real.dist_eq, hd1, abs_sub_comm, e1, abs_of_nonneg (div_nonneg (by linarith) hpow.le)]
              refine lt_of_le_of_lt ?_ hsmall
              exact div_le_div_of_nonneg_right (by linarith) hpow.le
            have hdb : dist (dyadic K (i+1)) t < η := by
              rw [Real.dist_eq, hd2, e2, abs_of_nonneg (div_nonneg (by linarith) hpow.le)]
              refine lt_of_le_of_lt ?_ hsmall
              exact div_le_div_of_nonneg_right (by linarith) hpow.le
            have hxa := hη' ha_mem hda
            have hxb := hη' hb_mem hdb
            rw [Real.dist_eq] at hxa hxb ⊢
            rw [hinterp]
            have hl0 : 0 ≤ (2:ℝ) ^ K * t - i := by linarith
            have hl1 : 0 ≤ 1 - ((2:ℝ) ^ K * t - i) := by linarith
            have : x (dyadic K i) + ((2:ℝ) ^ K * t - i) * (x (dyadic K (i+1)) - x (dyadic K i)) - x t
                = (1 - ((2:ℝ) ^ K * t - i)) * (x (dyadic K i) - x t)
                  + ((2:ℝ) ^ K * t - i) * (x (dyadic K (i+1)) - x t) := by ring
            rw [this]
            calc _ ≤ |(1 - ((2:ℝ) ^ K * t - i)) * (x (dyadic K i) - x t)|
                  + |((2:ℝ) ^ K * t - i) * (x (dyadic K (i+1)) - x t)| := abs_add_le _ _
              _ = (1 - ((2:ℝ) ^ K * t - i)) * |x (dyadic K i) - x t|
                  + ((2:ℝ) ^ K * t - i) * |x (dyadic K (i+1)) - x t| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg hl1]
              _ ≤ (1 - ((2:ℝ) ^ K * t - i)) * (ε/2) + ((2:ℝ) ^ K * t - i) * (ε/2) :=
                  add_le_add (mul_le_mul_of_nonneg_left hxa.le hl1) (mul_le_mul_of_nonneg_left hxb.le hl0)
              _ < ε := by linarith
          have e : (2:ℝ) ^ (-c * ((n:ℝ) + 1)) = r ^ (n+1) := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            push_cast; ring_nf
          rw [e]
          intro s hs t ht hst
          simp only [Real.norm_eq_abs]
          have hp : 0 ≤ (t - s) ^ alpha := Real.rpow_nonneg (by linarith [hst]) _
          have hlim : Filter.Tendsto (fun K : ℕ => |(interp x K t - interp x n t) - (interp x K s - interp x n s)|)
              Filter.atTop (nhds (|(x t - interp x n t) - (x s - interp x n s)|)) :=
            (continuous_abs.tendsto _).comp
              (((conv t ht).sub tendsto_const_nhds).sub ((conv s hs).sub tendsto_const_nhds))
          refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n, fun K hK => ?_⟩)
          refine (tele K hK s hs t ht hst).trans ?_
          have hrK : 0 ≤ r ^ (K+1) := by positivity
          have h1r : 0 < 1 - r := by linarith
          have : A * ((r ^ (n+1) - r ^ (K+1)) / (1 - r)) ≤ A * r ^ (n+1) / (1 - r) := by
            rw [mul_div_assoc]
            apply mul_le_mul_of_nonneg_left _ hA0.le
            exact div_le_div_of_nonneg_right (by linarith) h1r.le
          exact mul_le_mul_of_nonneg_right this hp
