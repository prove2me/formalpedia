-- Prove2me | solution 1 for HighUncertHT.Game.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:33:19.062264+00:00
-- url     : https://prove2.me/submissions/cbca3e8e-3d17-472c-bd39-2eb551e18aa0

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_2c.hex_d9.Def_HighUncertHT_Game_Skorokhod
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
import Theorems.hex_65.hex_bd.Thm_HighUncertHT_Game_lemma_6_maximal
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal

namespace HighUncertHT.Game.L3

variable {L : ℕ} (S : Setting L) (n : ℕ) (a : ControlPath L)

/-- centered partial sums `Σ_{i<m} (J_{i+1} - ξ_{i+1})` along a control path -/
noncomputable def Mc (ℓ : Fin L) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ((a i).2 ℓ - mean ((a i).1 ℓ))

/-- `n^{-1/2} max_{m ≤ ⌊nt⌋} |Mc m|` -/
noncomputable def Yc (ℓ : Fin L) (t : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * (Finset.range (⌊(n : ℝ) * t⌋₊ + 1)).sup' Finset.nonempty_range_add_one
    (fun m => |Mc a ℓ m|)

lemma Yc_nonneg (ℓ : Fin L) (t : ℝ) : 0 ≤ Yc n a ℓ t :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    ((abs_nonneg _).trans (Finset.le_sup' (fun m => |Mc a ℓ m|) (Finset.mem_range.2 (Nat.succ_pos _))))

lemma abs_Mc_le (ℓ : Fin L) {t : ℝ} {m : ℕ} (hm : m ≤ ⌊(n : ℝ) * t⌋₊) (hn : 1 ≤ n) :
    (Real.sqrt n)⁻¹ * |Mc a ℓ m| ≤ Yc n a ℓ t := by
  unfold Yc
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun m => |Mc a ℓ m|) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
    (inv_nonneg.2 (Real.sqrt_nonneg _))

lemma mean_eq {π : ProbabilityMeasure ℝ} {μℓ : ℝ} (hn : 1 ≤ n) :
    mean π = 1 / μℓ + drift π μℓ n / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold drift
  field_simp
  ring

lemma sum_decomp (hn : 1 ≤ n) (ℓ : Fin L) {m k : ℕ} (hkm : k ≤ m) :
    ∑ i ∈ Finset.Ico k m, (a i).2 ℓ = (Mc a ℓ m - Mc a ℓ k) + ((m : ℝ) - k) / S.μ ℓ +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.Ico k m, drift ((a i).1 ℓ) (S.μ ℓ) n := by
  have h1 : Mc a ℓ m - Mc a ℓ k = ∑ i ∈ Finset.Ico k m, ((a i).2 ℓ - mean ((a i).1 ℓ)) := by
    unfold Mc; rw [Finset.sum_Ico_eq_sub _ hkm]
  have h2 : ∑ i ∈ Finset.Ico k m, mean ((a i).1 ℓ) = ((m : ℝ) - k) / S.μ ℓ +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.Ico k m, drift ((a i).1 ℓ) (S.μ ℓ) n := by
    simp_rw [mean_eq n (μℓ := S.μ ℓ) hn, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Finset.mul_sum]
    rw [Nat.cast_sub hkm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
  rw [h1, add_assoc, ← h2, Finset.sum_sub_distrib]
  ring


lemma arrivals_eq (hn : 1 ≤ n) (ℓ : Fin L) (u : ℝ) :
    arrivals n a u ℓ = Mc a ℓ ⌊(n : ℝ) * u⌋₊ + (⌊(n : ℝ) * u⌋₊ : ℝ) / S.μ ℓ +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * u⌋₊, drift ((a i).1 ℓ) (S.μ ℓ) n := by
  have := sum_decomp S n a hn ℓ (Nat.zero_le ⌊(n : ℝ) * u⌋₊)
  rw [← Finset.range_eq_Ico] at this
  unfold arrivals
  rw [this]
  simp [Mc]

lemma sum_drift_le {Bd : ℝ} (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) (ℓ : Fin L)
    (s : Finset ℕ) : |∑ i ∈ s, drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ s.card * Bd := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ ∑ _i ∈ s, Bd := Finset.sum_le_sum fun i _ => hd i ℓ
    _ = s.card * Bd := by simp

/-- the scaled netput `√n ψ(u) = n^{-1/2}(A^{tot}_u - n u)` -/
noncomputable def phi (u : ℝ) : ℝ := (Real.sqrt n)⁻¹ * (∑ ℓ, arrivals n a u ℓ - n * u)

lemma phi_bound (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {u t : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) :
    |phi n a u| ≤ ∑ ℓ, Yc n a ℓ t + 1 + L * Bd * t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hsi : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
  set m := ⌊(n : ℝ) * u⌋₊ with hm
  have hmt : m ≤ ⌊(n : ℝ) * t⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hut hnpos.le)
  have hm1 : (m : ℝ) ≤ n * u := Nat.floor_le (by positivity)
  have hm2 : n * u < m + 1 := Nat.lt_floor_add_one _
  have heavy : ∑ ℓ, (1 : ℝ) / S.μ ℓ = 1 := by simpa [one_div] using S.heavy
  have hphi : phi n a u = ∑ ℓ, (Real.sqrt n)⁻¹ * Mc a ℓ m + (Real.sqrt n)⁻¹ * (m - n * u) +
      (n : ℝ)⁻¹ * ∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n := by
    unfold phi
    simp_rw [arrivals_eq S n a hn, Finset.sum_add_distrib, ← hm]
    have : ∑ ℓ, (m : ℝ) / S.μ ℓ = m := by
      rw [show (fun ℓ => (m : ℝ) / S.μ ℓ) = fun ℓ => (m : ℝ) * (1 / S.μ ℓ) by
        funext ℓ; ring, ← Finset.mul_sum, heavy, mul_one]
    rw [this, ← hsq, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hphi]
  have h1 : |∑ ℓ, (Real.sqrt n)⁻¹ * Mc a ℓ m| ≤ ∑ ℓ, Yc n a ℓ t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
    exact abs_Mc_le n a ℓ hmt hn
  have h2 : |(Real.sqrt n)⁻¹ * (m - n * u)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
    have : |(m : ℝ) - n * u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc (Real.sqrt n)⁻¹ * |(m : ℝ) - n * u| ≤ 1 * 1 :=
          mul_le_mul hsi this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h3 : |(n : ℝ)⁻¹ * ∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ L * Bd * t := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hnpos)]
    have hsum : |∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ L * (m * Bd) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ℓ, |∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ ∑ _ℓ : Fin L, (m * Bd) :=
            Finset.sum_le_sum fun ℓ _ => by simpa using sum_drift_le S n a hd ℓ (Finset.range m)
        _ = L * (m * Bd) := by simp
    have hmn : (m : ℝ) / n ≤ t := by rw [div_le_iff₀ hnpos]; nlinarith
    calc (n : ℝ)⁻¹ * |∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n|
        ≤ (n : ℝ)⁻¹ * (L * (m * Bd)) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hnpos.le)
      _ = L * Bd * (m / n) := by ring
      _ ≤ L * Bd * t := mul_le_mul_of_nonneg_left hmn (by positivity)
  calc _ ≤ |∑ ℓ, (Real.sqrt n)⁻¹ * Mc a ℓ m + (Real.sqrt n)⁻¹ * (m - n * u)| +
        |(n : ℝ)⁻¹ * ∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n| := abs_add_le _ _
    _ ≤ (|∑ ℓ, (Real.sqrt n)⁻¹ * Mc a ℓ m| + |(Real.sqrt n)⁻¹ * (m - n * u)|) +
        |(n : ℝ)⁻¹ * ∑ ℓ, ∑ i ∈ Finset.range m, drift ((a i).1 ℓ) (S.μ ℓ) n| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith


/-! ### The total workload -/

/-- the bound `K₀ = Σ_ℓ Y_ℓ + 1 + L B t` on the scaled netput over `[0, t]` -/
noncomputable def K0 (Bd t : ℝ) : ℝ := ∑ ℓ, Yc n a ℓ t + 1 + L * Bd * t

lemma totalWorkload_eq (hn : 1 ≤ n) {B : EffortPath L} {s : ℝ}
    (hwc : ∑ ℓ, B s ℓ = s - skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s) :
    scaledTotalWorkload n a B s = phi n a s +
      Real.sqrt n * skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  unfold scaledTotalWorkload scaledWorkload workload scale phi
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hwc]
  set Γ := skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s
  have key : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    field_simp
    rw [Real.sq_sqrt hnpos.le]
  linear_combination Γ * key

lemma totalWorkload_bound (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {B : EffortPath L} {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t)
    (hwc : ∑ ℓ, B s ℓ = s - skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s) :
    |scaledTotalWorkload n a B s| ≤ 2 * K0 n a Bd t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  rw [totalWorkload_eq n a hn hwc]
  have hψ : ∀ v : ℝ, (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v = (Real.sqrt n)⁻¹ * phi n a v := by
    intro v
    unfold phi
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnpos.le, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hnpos.ne', one_mul]
  have hΓ0 : 0 ≤ skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s :=
    Real.iSup_nonneg fun v => le_max_right _ _
  have hΓ1 : Real.sqrt n * skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s ≤
      K0 n a Bd t := by
    have hne : Nonempty (Set.Icc (0 : ℝ) s) := ⟨⟨0, le_rfl, hs0⟩⟩
    rw [← le_div_iff₀' hsq]
    refine ciSup_le fun v => max_le ?_ ?_
    · dsimp only
      rw [hψ, le_div_iff₀' hsq, mul_neg, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
      exact (neg_le_abs _).trans (phi_bound S n a hn hBd hd v.2.1 (v.2.2.trans hst))
    · have : 0 ≤ K0 n a Bd t := by
        unfold K0
        have := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => Yc_nonneg n a ℓ t
        have ht : 0 ≤ t := hs0.trans hst
        positivity
      positivity
  have hφ := phi_bound S n a hn hBd hd hs0 hst
  unfold K0 at hΓ1 ⊢
  rw [abs_le]
  constructor
  · have := neg_abs_le (phi n a s)
    nlinarith [mul_nonneg hsq.le hΓ0]
  · have := le_abs_self (phi n a s)
    linarith


/-! ### The queue lengths -/

lemma B_mono {B : EffortPath L} (hB : LipSim B) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (ℓ : Fin L) : B s ℓ ≤ B s' ℓ := by
  rcases eq_or_lt_of_le hss with rfl | hlt
  · exact le_rfl
  have h := ((hB.2 s s' hs hlt).1 ℓ).1
  have hd : 0 < s' - s := sub_pos.2 hlt
  have := mul_nonneg h hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith

open Classical in
/-- departures with the monotone reading of the departure condition -/
noncomputable def depM (B : EffortPath L) (s : ℝ) (ℓ : Fin L) : ℕ :=
  ((Finset.range (⌊(n : ℝ) * s⌋₊ + 1)).filter
    (fun k : ℕ => arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ)).sup id

lemma departures_eq {B : EffortPath L} (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    departures n a B s ℓ = depM n a B s ℓ := by
  classical
  unfold departures depM
  congr 1
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨s', hs', h⟩
    exact h.trans (mul_le_mul_of_nonneg_left (B_mono hB hs'.1 hs'.2 ℓ) (Nat.cast_nonneg n))
  · intro h
    exact ⟨s, ⟨hs, le_rfl⟩, h⟩

lemma arrivals_nat (hn : 1 ≤ n) (ℓ : Fin L) (k : ℕ) :
    arrivals n a ((k : ℝ) / n) ℓ = ∑ i ∈ Finset.range k, (a i).2 ℓ := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold arrivals
  rw [mul_div_cancel₀ (k : ℝ) hnpos, Nat.floor_natCast]

lemma queue_bound (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {B : EffortPath L} (hB : LipSim B)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ℓ : Fin L)
    (hW : 0 ≤ workload n a B s ℓ) :
    scaledQueue n a B s ℓ ≤ 1 + S.μ ℓ * (scaledWorkload n a B s ℓ + 2 * Yc n a ℓ t + t * Bd) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set r := (Real.sqrt n)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hsq
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hrr : r * r = (n : ℝ)⁻¹ := by rw [hr, ← mul_inv, Real.mul_self_sqrt hnpos.le]
  have hμ := S.μ_pos ℓ
  have hY := Yc_nonneg n a ℓ t
  have ht0 : 0 ≤ t := hs0.trans hst
  have hWs : 0 ≤ scaledWorkload n a B s ℓ := mul_nonneg hr0.le hW
  set Ns := ⌊(n : ℝ) * s⌋₊ with hNs
  have hNsn : (Ns : ℝ) ≤ n * s := Nat.floor_le (by positivity)
  have hNst : Ns ≤ ⌊(n : ℝ) * t⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst hnpos.le)
  set D := depM n a B s ℓ with hD
  have hDle : D ≤ Ns := by
    refine Finset.sup_le fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    simp only [id]
    omega
  have hq : scaledQueue n a B s ℓ = r * ((Ns : ℝ) - D) := by
    unfold scaledQueue queue scale
    rw [departures_eq n a hB hs0 ℓ, ← hD, ← hNs, Nat.cast_sub hDle]
  rw [hq]
  rcases eq_or_lt_of_le hDle with hDN | hDN
  · rw [hDN, sub_self, mul_zero]
    positivity
  set k := D + 1 with hk
  have hkN : k ≤ Ns := hDN
  have hknot : ¬ arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ := by
    intro h
    have hmem : k ∈ (Finset.range (Ns + 1)).filter
        (fun k : ℕ => arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
    have : k ≤ D := by
      rw [hD]; unfold depM; exact Finset.le_sup (f := id) hmem
    omega
  rw [arrivals_nat n a hn ℓ k] at hknot
  push Not at hknot
  have hWeq : workload n a B s ℓ = ∑ i ∈ Finset.range Ns, (a i).2 ℓ - n * B s ℓ := rfl
  have hsplit : ∑ i ∈ Finset.range Ns, (a i).2 ℓ =
      ∑ i ∈ Finset.range k, (a i).2 ℓ + ∑ i ∈ Finset.Ico k Ns, (a i).2 ℓ := by
    rw [Finset.sum_Ico_eq_sub _ hkN]; ring
  have hdec := sum_decomp S n a hn ℓ hkN
  have hdrift := sum_drift_le S n a hd ℓ (Finset.Ico k Ns)
  rw [Nat.card_Ico] at hdrift
  set x : ℝ := (Ns : ℝ) - k with hx
  have hxcast : ((Ns - k : ℕ) : ℝ) = x := by rw [Nat.cast_sub hkN]
  rw [hxcast] at hdrift
  have hx0 : 0 ≤ x := by rw [hx, sub_nonneg]; exact_mod_cast hkN
  have hMN := abs_Mc_le n a ℓ hNst hn
  have hMk := abs_Mc_le n a ℓ (le_trans hkN hNst) hn
  -- the key inequality `x / μ < W + |M_N| + |M_k| + r x Bd`
  have hds : r * ∑ i ∈ Finset.Ico k Ns, drift ((a i).1 ℓ) (S.μ ℓ) n ≥ -(r * (x * Bd)) := by
    have := neg_abs_le (∑ i ∈ Finset.Ico k Ns, drift ((a i).1 ℓ) (S.μ ℓ) n)
    nlinarith
  have hkey : x / S.μ ℓ < workload n a B s ℓ + |Mc a ℓ Ns| + |Mc a ℓ k| + r * (x * Bd) := by
    have h1 := neg_le_abs (Mc a ℓ Ns)
    have h2 := le_abs_self (Mc a ℓ k)
    rw [← hr] at hdec
    have hWexp : workload n a B s ℓ = ∑ i ∈ Finset.range k, (a i).2 ℓ +
        ((Mc a ℓ Ns - Mc a ℓ k) + x / S.μ ℓ +
          r * ∑ i ∈ Finset.Ico k Ns, drift ((a i).1 ℓ) (S.μ ℓ) n) - n * B s ℓ := by
      rw [hWeq, hsplit, hdec]
    linarith
  have hkey2 : x < S.μ ℓ * (workload n a B s ℓ + |Mc a ℓ Ns| + |Mc a ℓ k| + r * (x * Bd)) := by
    rwa [div_lt_iff₀' hμ] at hkey
  have hxn : x * (n : ℝ)⁻¹ ≤ t := by
    rw [← div_eq_mul_inv, div_le_iff₀ hnpos]
    have : x ≤ Ns := by rw [hx]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith
  have hfin : r * x ≤ S.μ ℓ * (scaledWorkload n a B s ℓ + 2 * Yc n a ℓ t + t * Bd) := by
    have e1 : r * workload n a B s ℓ = scaledWorkload n a B s ℓ := rfl
    have e2 : r * (r * (x * Bd)) = x * (n : ℝ)⁻¹ * Bd := by rw [← mul_assoc, hrr]; ring
    have e3 : x * (n : ℝ)⁻¹ * Bd ≤ t * Bd := mul_le_mul_of_nonneg_right hxn hBd
    have := mul_lt_mul_of_pos_left hkey2 hr0
    have e4 : r * (S.μ ℓ * (workload n a B s ℓ + |Mc a ℓ Ns| + |Mc a ℓ k| + r * (x * Bd))) =
        S.μ ℓ * (r * workload n a B s ℓ + r * |Mc a ℓ Ns| + r * |Mc a ℓ k| + r * (r * (x * Bd))) := by
      ring
    rw [e4, e1, e2] at this
    have e5 : r * |Mc a ℓ Ns| + r * |Mc a ℓ k| + x * (n : ℝ)⁻¹ * Bd ≤ 2 * Yc n a ℓ t + t * Bd := by
      linarith
    have e6 := mul_le_mul_of_nonneg_left e5 hμ.le
    linarith
  have : r * ((Ns : ℝ) - D) = r * x + r := by
    rw [hx, hk]; push_cast; ring
  rw [this]
  linarith


/-! ### Pathwise bounds on `[0, t]` -/

lemma supNorm_W_le (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {B : EffortPath L} {t : ℝ}
    (hwc : ∀ s : ℝ, 0 ≤ s →
      ∑ ℓ, B s ℓ = s - skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s) :
    supNorm (fun s => scaledTotalWorkload n a B s) t ≤ ENNReal.ofReal (2 * K0 n a Bd t) :=
  iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal
    (totalWorkload_bound S n a hn hBd hd hs.1 hs.2 (hwc s hs.1))

lemma supNorm_Q_le (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {B : EffortPath L} (hB : LipSim B) {t : ℝ}
    (hwc : ∀ s : ℝ, 0 ≤ s →
      ∑ ℓ, B s ℓ = s - skorokhodΓ₂ (fun v => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a v ℓ - v) s)
    (hW : ∀ s : ℝ, 0 ≤ s → ∀ ℓ, 0 ≤ workload n a B s ℓ) :
    supNorm (fun s => scaledTotalQueue n a B s) t ≤
      ENNReal.ofReal (∑ ℓ, (1 + S.μ ℓ * (2 * K0 n a Bd t + 2 * Yc n a ℓ t + t * Bd))) := by
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hQ0 : 0 ≤ scaledTotalQueue n a B s :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg hr0 (Nat.cast_nonneg _)
  rw [abs_of_nonneg hQ0]
  have hWtot := totalWorkload_bound S n a hn hBd hd hs.1 hs.2 (hwc s hs.1)
  refine Finset.sum_le_sum fun ℓ _ => (queue_bound S n a hn hBd hd hB hs.1 hs.2 ℓ
    (hW s hs.1 ℓ)).trans ?_
  have hWl : scaledWorkload n a B s ℓ ≤ 2 * K0 n a Bd t := by
    have h1 : scaledWorkload n a B s ℓ ≤ scaledTotalWorkload n a B s :=
      Finset.single_le_sum (f := fun ℓ => scaledWorkload n a B s ℓ)
        (fun i _ => mul_nonneg hr0 (hW s hs.1 i)) (Finset.mem_univ ℓ)
    exact h1.trans ((le_abs_self _).trans hWtot)
  have hμ := S.μ_pos ℓ
  gcongr

/-! ### Measurability of the martingale maxima -/

section meas

variable {S} {n} (f : AdversaryControl S n)

instance law_isProb : IsProbabilityMeasure f.law := by
  unfold AdversaryControl.law; infer_instance

lemma kmap (m : ℕ) (x : (i : Finset.Iic m) → (Fin L → ℝ)) (ℓ : Fin L) :
    (f.kernel m x).map (fun y => y ℓ) = (f.policy m x ℓ : Measure ℝ) := by
  classical
  rw [f.kernel_eq]
  rw [show (fun y : Fin L → ℝ => y ℓ) = Function.eval ℓ from rfl, Measure.pi_map_eval]
  simp

lemma measurable_mean (m : ℕ) (ℓ : Fin L) :
    Measurable (fun x : (i : Finset.Iic m) → (Fin L → ℝ) => mean (f.policy m x ℓ)) := by
  have h : Measurable (fun x : (i : Finset.Iic m) → (Fin L → ℝ) =>
      ∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)) :=
    Measurable.lintegral_kernel (ENNReal.measurable_ofReal.comp (measurable_pi_apply ℓ))
  convert h.ennreal_toReal using 1
  funext x
  have hnn : ∀ᵐ z ∂(f.policy m x ℓ : Measure ℝ), 0 ≤ z := by
    rw [ae_iff]
    have : {z : ℝ | ¬ 0 ≤ z} = Set.Iio 0 := by ext z; simp
    rw [this]
    exact S.cls_support n ℓ _ (f.policy_mem m x ℓ)
  rw [show (∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)) =
      ∫⁻ z, ENNReal.ofReal z ∂(f.policy m x ℓ : Measure ℝ) by
    rw [← kmap f m x ℓ, lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply ℓ)],
    mean, integral_eq_lintegral_of_nonneg_ae hnn aestronglyMeasurable_id]

lemma measurable_Mc (ℓ : Fin L) (m : ℕ) : Measurable (fun ω => Mc (f.ctrlPath ω) ℓ m) := by
  unfold Mc
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun ω : ℕ → Fin L → ℝ => ω (i + 1) ℓ) :=
    (measurable_pi_apply ℓ).comp (measurable_pi_apply (i + 1))
  have h2 : Measurable (fun ω : ℕ → Fin L → ℝ => mean (f.policy i (frestrictLe i ω) ℓ)) :=
    (measurable_mean f i ℓ).comp (measurable_frestrictLe i)
  exact h1.sub h2

lemma measurable_Yc (ℓ : Fin L) (t : ℝ) : Measurable (fun ω => Yc n (f.ctrlPath ω) ℓ t) := by
  unfold Yc
  exact measurable_const.mul (Finset.measurable_range_sup'' fun k _ =>
    (measurable_Mc f ℓ k).abs)

lemma Yc_le_supNorm (hn : 1 ≤ n) (ℓ : Fin L) {t : ℝ} (ω : ℕ → Fin L → ℝ) :
    ENNReal.ofReal (Yc n (f.ctrlPath ω) ℓ t) ≤
      supNorm (fun s => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
        ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))) t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases ht : 0 ≤ t
  swap
  · push Not at ht
    have h0 : ⌊(n : ℝ) * t⌋₊ = 0 := Nat.floor_eq_zero.2 (by nlinarith)
    have : Yc n (f.ctrlPath ω) ℓ t = 0 := by
      unfold Yc
      apply mul_eq_zero_of_right
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m hm => ?_
        rw [Finset.mem_range, h0] at hm
        have : m = 0 := by omega
        subst this
        simp [Mc]
      · exact (abs_nonneg _).trans (Finset.le_sup' (fun m => |Mc (f.ctrlPath ω) ℓ m|)
          (Finset.mem_range.2 (Nat.succ_pos _)))
    rw [this, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one
    (n := ⌊(n : ℝ) * t⌋₊)) (fun m => |Mc (f.ctrlPath ω) ℓ m|)
  unfold Yc
  rw [hmax]
  rw [Finset.mem_range, Nat.lt_succ_iff] at hm
  have hs0 : (0 : ℝ) ≤ m / n := by positivity
  have hst : (m : ℝ) / n ≤ t := by
    rw [div_le_iff₀ hnpos]
    have := Nat.floor_le (mul_nonneg hnpos.le ht)
    have : (m : ℝ) ≤ ⌊(n : ℝ) * t⌋₊ := by exact_mod_cast hm
    nlinarith
  refine le_trans ?_ (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) t) =>
    ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
      ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|) ((m : ℝ) / n) ⟨hs0, hst⟩)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_cancel₀ (m : ℝ) hnpos.ne', Nat.floor_natCast, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  rfl

end meas


/-! ### Integrated bound -/

lemma real_sq_bound {C1 t : ℝ} (Y : Fin L → ℝ) (hY : ∀ ℓ, 0 ≤ Y ℓ) :
    (C1 * (1 + t + ∑ ℓ, Y ℓ)) ^ 2 ≤ 3 * C1 ^ 2 * (1 + t ^ 2) + ∑ ℓ, 3 * C1 ^ 2 * L * Y ℓ ^ 2 := by
  have h1 : (∑ ℓ, Y ℓ) ^ 2 ≤ L * ∑ ℓ, Y ℓ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L))) (f := Y)
    simpa using this
  have h2 : (1 + t + ∑ ℓ, Y ℓ) ^ 2 ≤ 3 * (1 + t ^ 2 + (∑ ℓ, Y ℓ) ^ 2) := by
    nlinarith [sq_nonneg (1 - t), sq_nonneg (1 - ∑ ℓ, Y ℓ), sq_nonneg (t - ∑ ℓ, Y ℓ)]
  rw [mul_pow, ← Finset.mul_sum]
  have hc : 0 ≤ C1 ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left h2 hc
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * C1 ^ 2)
  nlinarith

end HighUncertHT.Game.L3

open HighUncertHT.Game HighUncertHT.Game.L3 in
theorem solution {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ f : AdversaryControl S n,
      ∀ β ∈ admissibleStrategies S n,
        (∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω) (β (f.ctrlPath ω)) s) t ^ 2
            ∂f.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2)) ∧
        (∫⁻ ω, supNorm (fun s => scaledTotalQueue n (f.ctrlPath ω) (β (f.ctrlPath ω)) s) t ^ 2
            ∂f.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2)) := by
  obtain ⟨B0, hB0⟩ := Kn_bounded S
  obtain ⟨c6, hc6⟩ := lemma_6_maximal S
  set Bd := max B0 0
  have hBd : 0 ≤ Bd := le_max_right _ _
  set c6' := max c6 0
  have hc6' : 0 ≤ c6' := le_max_right _ _
  set μs := ∑ ℓ, S.μ ℓ
  have hμs : 0 ≤ μs := Finset.sum_nonneg fun ℓ _ => (S.μ_pos ℓ).le
  set C1 := 2 + 2 * L * Bd + L + 4 * μs + 2 * μs * L * Bd + μs * Bd with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hC1a : 2 ≤ C1 := by rw [hC1def]; nlinarith [mul_nonneg hL0 hBd, mul_nonneg (mul_nonneg hμs hL0) hBd, mul_nonneg hμs hBd]
  have hC1b : 2 * L * Bd ≤ C1 := by rw [hC1def]; nlinarith [mul_nonneg hL0 hBd, mul_nonneg (mul_nonneg hμs hL0) hBd, mul_nonneg hμs hBd]
  have hC1c : L + 2 * μs ≤ C1 := by rw [hC1def]; nlinarith [mul_nonneg hL0 hBd, mul_nonneg (mul_nonneg hμs hL0) hBd, mul_nonneg hμs hBd]
  have hC1d : 4 * μs ≤ C1 := by rw [hC1def]; nlinarith [mul_nonneg hL0 hBd, mul_nonneg (mul_nonneg hμs hL0) hBd, mul_nonneg hμs hBd]
  have hC1e : 2 * μs * L * Bd + μs * Bd ≤ C1 := by rw [hC1def]; nlinarith [mul_nonneg hL0 hBd, mul_nonneg (mul_nonneg hμs hL0) hBd, mul_nonneg hμs hBd]
  refine ⟨3 * C1 ^ 2 * (1 + L ^ 2 * c6'), fun n hn t ht f β hβ => ?_⟩
  have hae := ae_ctrlPath_mem_pathSpace S n f
  -- drift bound on the path space
  have hd : ∀ a ∈ pathSpace S n, ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd := fun a ha i ℓ =>
    ((hB0 n ℓ (drift ((a i).1 ℓ) (S.μ ℓ) n, halfVar ((a i).1 ℓ)) ⟨_, (ha i).1 ℓ, rfl⟩).1).trans
      (le_max_left _ _)
  -- the common pathwise majorant
  set Y : Fin L → (ℕ → Fin L → ℝ) → ℝ := fun ℓ ω => Yc n (f.ctrlPath ω) ℓ t
  have hY0 : ∀ ℓ ω, 0 ≤ Y ℓ ω := fun ℓ ω => Yc_nonneg n _ ℓ t
  have hmaj : ∀ᵐ ω ∂f.law,
      supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω) (β (f.ctrlPath ω)) s) t ≤
        ENNReal.ofReal (C1 * (1 + t + ∑ ℓ, Y ℓ ω)) ∧
      supNorm (fun s => scaledTotalQueue n (f.ctrlPath ω) (β (f.ctrlPath ω)) s) t ≤
        ENNReal.ofReal (C1 * (1 + t + ∑ ℓ, Y ℓ ω)) := by
    filter_upwards [hae] with ω hω
    have hB := hβ.2.1 _ hω
    have hW := hβ.2.2.1 _ hω
    have hwc := hβ.2.2.2.1 _ hω
    have hsY : 0 ≤ ∑ ℓ, Y ℓ ω := Finset.sum_nonneg fun ℓ _ => hY0 ℓ ω
    constructor
    · refine (supNorm_W_le S n _ hn hBd (hd _ hω) hwc).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold K0
      have e1 := mul_le_mul_of_nonneg_right hC1b ht
      have e2 := mul_le_mul_of_nonneg_right hC1a hsY
      linarith
    · refine (supNorm_Q_le S n _ hn hBd (hd _ hω) hB hwc hW).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum : ∑ ℓ, (1 + S.μ ℓ * (2 * K0 n (f.ctrlPath ω) Bd t + 2 * Y ℓ ω + t * Bd)) ≤
          L + μs * (2 * K0 n (f.ctrlPath ω) Bd t) + 2 * (μs * ∑ ℓ, Y ℓ ω) + μs * (t * Bd) := by
        have hYl : ∀ ℓ, Y ℓ ω ≤ ∑ ℓ, Y ℓ ω := fun ℓ =>
          Finset.single_le_sum (f := fun ℓ => Y ℓ ω) (fun i _ => hY0 i ω) (Finset.mem_univ ℓ)
        have : ∑ ℓ, (1 + S.μ ℓ * (2 * K0 n (f.ctrlPath ω) Bd t + 2 * Y ℓ ω + t * Bd)) ≤
            ∑ ℓ, (1 + S.μ ℓ * (2 * K0 n (f.ctrlPath ω) Bd t + 2 * ∑ ℓ, Y ℓ ω + t * Bd)) :=
          Finset.sum_le_sum fun ℓ _ => by
            have := S.μ_pos ℓ
            have := hYl ℓ
            nlinarith
        refine this.trans (le_of_eq ?_)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_mul]
        ring
      refine hsum.trans ?_
      unfold K0
      have e1 := mul_le_mul_of_nonneg_right hC1d hsY
      have e2 := mul_le_mul_of_nonneg_right hC1e ht
      linarith
  -- integrate the square of the majorant
  have hmeasY : ∀ ℓ, Measurable (Y ℓ) := fun ℓ => measurable_Yc f ℓ t
  have hEY : ∀ ℓ, ∫⁻ ω, ENNReal.ofReal (Y ℓ ω) ^ 2 ∂f.law ≤ ENNReal.ofReal (c6' * t) := by
    intro ℓ
    refine le_trans (lintegral_mono fun ω => ?_) ((hc6 n hn t ht f ℓ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
    exact pow_le_pow_left₀ zero_le (Yc_le_supNorm f hn ℓ ω) 2
  have hint : ∫⁻ ω, ENNReal.ofReal (C1 * (1 + t + ∑ ℓ, Y ℓ ω)) ^ 2 ∂f.law ≤
      ENNReal.ofReal (3 * C1 ^ 2 * (1 + L ^ 2 * c6') * (t + 1) ^ 2) := by
    have hpt : ∀ ω, ENNReal.ofReal (C1 * (1 + t + ∑ ℓ, Y ℓ ω)) ^ 2 ≤
        ENNReal.ofReal (3 * C1 ^ 2 * (1 + t ^ 2)) +
          ∑ ℓ, ENNReal.ofReal (3 * C1 ^ 2 * L) * ENNReal.ofReal (Y ℓ ω) ^ 2 := by
      intro ω
      have hsY : 0 ≤ ∑ ℓ, Y ℓ ω := Finset.sum_nonneg fun ℓ _ => hY0 ℓ ω
      rw [← ENNReal.ofReal_pow (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (real_sq_bound (fun ℓ => Y ℓ ω) fun ℓ => hY0 ℓ ω)).trans
        (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun ℓ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => by positivity)]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hY0 ℓ ω)]
    calc ∫⁻ ω, ENNReal.ofReal (C1 * (1 + t + ∑ ℓ, Y ℓ ω)) ^ 2 ∂f.law
        ≤ ∫⁻ ω, (ENNReal.ofReal (3 * C1 ^ 2 * (1 + t ^ 2)) +
          ∑ ℓ, ENNReal.ofReal (3 * C1 ^ 2 * L) * ENNReal.ofReal (Y ℓ ω) ^ 2) ∂f.law :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (3 * C1 ^ 2 * (1 + t ^ 2)) +
          ∑ ℓ, ENNReal.ofReal (3 * C1 ^ 2 * L) * ∫⁻ ω, ENNReal.ofReal (Y ℓ ω) ^ 2 ∂f.law := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finset_sum (s := Finset.univ) (f := fun ℓ ω =>
              ENNReal.ofReal (3 * C1 ^ 2 * L) * ENNReal.ofReal (Y ℓ ω) ^ 2) fun ℓ _ =>
              ((ENNReal.measurable_ofReal.comp (hmeasY ℓ)).pow_const 2).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * C1 ^ 2 * (1 + t ^ 2)) +
          ∑ _ℓ : Fin L, ENNReal.ofReal (3 * C1 ^ 2 * L) * ENNReal.ofReal (c6' * t) := by
          gcongr with ℓ _
          exact hEY ℓ
      _ = ENNReal.ofReal (3 * C1 ^ 2 * (1 + t ^ 2) + L * (3 * C1 ^ 2 * L * (c6' * t))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 + t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
          have h2 : t ≤ (t + 1) ^ 2 := by nlinarith
          have hL : (0 : ℝ) ≤ L ^ 2 * c6' := by positivity
          have := mul_le_mul_of_nonneg_left h2 hL
          have hC : 0 ≤ 3 * C1 ^ 2 := by positivity
          have e : 3 * C1 ^ 2 * (1 + t ^ 2) + L * (3 * C1 ^ 2 * L * (c6' * t)) =
              3 * C1 ^ 2 * ((1 + t ^ 2) + L ^ 2 * c6' * t) := by ring
          rw [e, mul_assoc (3 * C1 ^ 2)]
          apply mul_le_mul_of_nonneg_left _ hC
          nlinarith
  constructor
  · refine le_trans (lintegral_mono_ae ?_) hint
    filter_upwards [hmaj] with ω hω
    exact pow_le_pow_left₀ zero_le hω.1 2
  · refine le_trans (lintegral_mono_ae ?_) hint
    filter_upwards [hmaj] with ω hω
    exact pow_le_pow_left₀ zero_le hω.2 2
