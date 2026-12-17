-- Prove2me | solution 1 for SubmodGAPRandOrder.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:34:55.443563+00:00
-- url     : https://prove2.me/submissions/8da1b2a3-19f4-4828-a782-5a2f98bec0ac

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open Filter Topology Finset SubmodGAPRandOrder

private noncomputable def w (k : ℕ) : ℝ := 1 / ((k : ℝ) - 1)
private noncomputable def S (t n : ℕ) : ℝ := ∑ k ∈ Icc (t+1) n, w k
private noncomputable def D (t n : ℕ) : ℝ :=
  ∑ k ∈ Icc (t+1) n, w k * (1 - S t (k-1))

private lemma D_lower {t n : ℕ} (h : t ≤ n) : S t n - (S t n)^2/2 ≤ D t n := by
  induction n, h using Nat.le_induction with
  | base => simp [D,S]
  | succ n hn ih =>
    have hs : S t (n+1) = S t n + w (n+1) := sum_Icc_succ_top (by omega) _
    have hd : D t (n+1) = D t n + w (n+1) * (1 - S t n) := by
      unfold D
      rw [sum_Icc_succ_top (by omega)]
      simp
    rw [hs,hd]
    nlinarith [sq_nonneg (w (n+1))]

private lemma S_eq {t n : ℕ} (ht : 1 ≤ t) (h : t ≤ n) :
    S t n = (harmonic (n-1) : ℝ) - harmonic (t-1) := by
  induction n, h using Nat.le_induction with
  | base => simp [S]
  | succ n hn ih =>
    have hs : S t (n+1) = S t n + w (n+1) := sum_Icc_succ_top (by omega) _
    rw [hs, ih]
    simp only [Nat.add_sub_cancel, w, Nat.cast_add_one, add_sub_cancel_right]
    conv_rhs => lhs; rw [show n = (n-1)+1 by omega, harmonic_succ]
    push_cast
    have hc : ((n-1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    ring

private lemma D_eq (t n : ℕ) : fBound n t = ((t:ℝ)/n) * D t n := by
  unfold fBound D S w
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show Ico (t+1) i = Icc (t+1) (i-1) by
        ext j
        simp only [mem_Icc,mem_Ico] at *
        omega]

theorem solution :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Real.exp (Real.sqrt 2 - 2) * (Real.sqrt 2 - 1) - ε n ≤
        fBound n ⌊Real.exp (Real.sqrt 2 - 2) * n⌋₊ := by
  let a := Real.exp (Real.sqrt 2 - 2)
  let t (n : ℕ) := ⌊a * n⌋₊
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  have ht : ∀ n, t n ≤ n := fun n => Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg n))
  have htop : Tendsto t atTop atTop := tendsto_nat_floor_mul_atTop a ha
  have hratio : Tendsto (fun n : ℕ => (t n : ℝ)/n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => (harmonic (n-1) : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have hs : Tendsto (fun n : ℕ => n-1) atTop atTop := tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b+1,fun _ _ => by omega⟩)
    apply (Real.tendsto_harmonic_sub_log_add_one.comp hs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.cast_sub hn]
  have hS : Tendsto (fun n => S (t n) n) atTop (𝓝 (2 - Real.sqrt 2)) := by
    have hl := (hh.sub (hh.comp htop)).sub (hratio.log ha.ne')
    simp only [sub_self, zero_sub, a, Real.log_exp] at hl
    convert hl.congr' _ using 1
    · congr 1 <;> ring
    filter_upwards [htop.eventually_ge_atTop 1,eventually_ge_atTop 1] with n htn hn
    have h1 : (t n : ℝ) ≠ 0 := by exact_mod_cast (by omega : t n ≠ 0)
    have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Function.comp_apply, S_eq htn (ht n), Real.log_div h1 h2]
    ring
  let L (n : ℕ) := ((t n : ℝ)/n) * (S (t n) n - (S (t n) n)^2/2)
  have hL : Tendsto L atTop (𝓝 (a*(Real.sqrt 2-1))) := by
    convert hratio.mul (hS.sub ((hS.pow 2).div_const 2)) using 2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨fun n => a*(Real.sqrt 2-1) - L n, by simpa using (tendsto_const_nhds (x := a*(Real.sqrt 2-1))).sub hL, fun n => ?_⟩
  change a * _ - (a * _ - L n) ≤ fBound n (t n)
  rw [sub_sub_cancel, D_eq]
  exact mul_le_mul_of_nonneg_left (D_lower (ht n)) (by positivity)
