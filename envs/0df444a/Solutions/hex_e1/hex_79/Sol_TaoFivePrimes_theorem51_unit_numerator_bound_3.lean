-- Prove2me | solution 3 for TaoFivePrimes.theorem51_unit_numerator_bound
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:04:57.382312+00:00
-- url     : https://prove2.me/submissions/69b4a74d-cc8b-4eb1-b022-28716dc85374

-- OpenAI Codex for Barry Zhou. Tao, Theorem 5.1, unit numerator.
-- A shorter spacing argument pays for the cut in the repaired Vaughan split.
import Mathlib
import Theorems.hex_65.hex_01.Thm_TaoFivePrimes_theorem51_typeII_dyadic_representation
import Definitions.hex_c8.hex_b7.Def_TaoFivePrimes_TypeIEnvelopeInterfaces
import Theorems.hex_d0.hex_fd.Thm_TaoFivePrimes_theorem51_typeI_bound
import Theorems.hex_3a.hex_0a.Thm_TaoFivePrimes_theorem51_vaughan_split_repaired
import Theorems.hex_89.hex_40.Thm_Helfgott_large_sieve_opt2_book
import Theorems.hex_df.hex_be.Thm_TaoFivePrimes_abs_theorem51Centered_le
import Definitions.hex_30.hex_ef.Def_TaoFivePrimes_SmoothedExpSum
import Definitions.hex_48.hex_e5.Def_TaoFivePrimes_RepresentationCount
import Theorems.hex_06.hex_f0.Thm_TaoFivePrimes_norm_smoothedExpSum_le_zero_freq
import Theorems.hex_0d.hex_91.Thm_TaoFivePrimes_smoothedExpSum_zero_le_sup_mul_psi
import Theorems.hex_22.hex_51.Thm_TaoFivePrimes_rosser_schoenfeld_psi_le

set_option maxHeartbeats 1800000

noncomputable section
namespace UnitShort
open Finset TaoFivePrimes

private def oddRun (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, Odd i) ∧
    ∀ i ∈ s, ∀ k ∈ s, ∀ j, Odd j → i ≤ j → j ≤ k → j ∈ s

-- Translation by two cancels every term except the two endpoints.
private lemma run_sum (p : ℕ → ℂ) (z : ℂ) (hp : ∀ n, ‖p n‖ = 1)
    (hz : ∀ n, p (n+2) = p n * z) {C : ℝ} (hc : 0 ≤ C)
    (hd : 2 ≤ ‖z - 1‖ * C) (s : Finset ℕ) (hs : oddRun s) :
    ‖∑ n ∈ s, p n‖ ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  let a := s.min' hne
  let b := s.max' hne
  have ha : a ∈ s := min'_mem s hne
  have hb : b ∈ s := max'_mem s hne
  have hi (i) (h : i ∈ s.erase b) : i + 2 ∈ s.erase a := by
    obtain ⟨hne, hi⟩ := mem_erase.mp h
    have hai : a ≤ i := min'_le s i hi
    have hib : i ≤ b := le_max' s i hi
    obtain ⟨u, hu⟩ := hs.1 i hi
    obtain ⟨v, hv⟩ := hs.1 b hb
    exact mem_erase.mpr ⟨by omega, hs.2 a ha b hb _ ⟨u+1, by omega⟩ (by omega) (by omega)⟩
  have hj (j) (h : j ∈ s.erase a) : j - 2 ∈ s.erase b ∧ j - 2 + 2 = j := by
    obtain ⟨hne, hj⟩ := mem_erase.mp h
    have haj : a ≤ j := min'_le s j hj
    have hjb : j ≤ b := le_max' s j hj
    obtain ⟨u, hu⟩ := hs.1 a ha
    obtain ⟨v, hv⟩ := hs.1 j hj
    exact ⟨mem_erase.mpr ⟨by omega, hs.2 a ha b hb _ ⟨v-1, by omega⟩ (by omega) (by omega)⟩,
      by omega⟩
  have he : ∑ i ∈ s.erase b, p (i + 2) = ∑ j ∈ s.erase a, p j :=
    sum_nbij' (fun n => n + 2) (fun n => n - 2) hi (fun j h => (hj j h).1)
      (fun n _ => by omega) (fun j h => (hj j h).2) (fun _ _ => rfl)
  have ht : (∑ n ∈ s, p n) * (z - 1) = p (b+2) - p a := by
    rw [mul_sub, mul_one, sum_mul, ← add_sum_erase s (fun n => p n * z) hb,
      ← add_sum_erase s p ha]
    simp_rw [← hz, he]
    ring
  have hnorm : ‖∑ n ∈ s, p n‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, ht]
    exact (norm_sub_le _ _).trans (by rw [hp, hp]; norm_num)
  have h : ‖∑ n ∈ s, p n‖ * 2 ≤ 2 * C :=
    (mul_le_mul_of_nonneg_left hd (norm_nonneg (∑ n ∈ s, p n))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnorm hc)
  linarith only [h]

-- Peel off the lowest remaining layer. Bounding each horizontal slice
-- costs only the height of the peak, including a cut through the middle.
private lemma layer_sum (p : ℕ → ℂ) (f : ℕ → ℝ) {C B : ℝ} (hc : 0 ≤ C)
    (s : Finset ℕ) (c : ℝ) (hcb : c ≤ B) (hf : ∀ i ∈ s, c ≤ f i ∧ f i ≤ B)
    (hs : ‖∑ i ∈ s, p i‖ ≤ C)
    (hl : ∀ r, c ≤ r → ‖∑ i ∈ s.filter (fun i => r < f i), p i‖ ≤ C) :
    ‖∑ i ∈ s, ((f i - c : ℝ) : ℂ) * p i‖ ≤ (B - c) * C := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [sum_empty, norm_zero]
      exact mul_nonneg (sub_nonneg.mpr hcb) hc
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image f hn
    obtain ⟨hci, hib⟩ := hf i hi
    let t := s.filter (fun j => f i < f j)
    have hts : t ⊂ s := ⟨filter_subset _ _, fun h => (lt_irrefl _ (mem_filter.mp (h hi)).2)⟩
    have hrest := ih t hts (f i) hib (fun j hj => ⟨(mem_filter.mp hj).2.le,
      (hf j (mem_filter.mp hj).1).2⟩) (hl (f i) hci) (by
        intro r hr
        have he : t.filter (fun j => r < f j) = s.filter (fun j => r < f j) := by
          ext j
          simp only [t, mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hr.trans_lt h.2⟩, h.2⟩⟩
        rw [he]
        exact hl r (hci.trans hr))
    have hsplit : (∑ j ∈ s, ((f j - c : ℝ) : ℂ) * p j) =
        ((f i - c : ℝ) : ℂ) * (∑ j ∈ s, p j) +
        ∑ j ∈ t, ((f j - f i : ℝ) : ℂ) * p j := by
      have he : (∑ j ∈ t, ((f j - f i : ℝ) : ℂ) * p j) =
          ∑ j ∈ s, ((f j - f i : ℝ) : ℂ) * p j := by
        apply sum_subset hts.1
        intro j hj hjt
        have h : f j = f i := le_antisymm
          (not_lt.mp fun h => hjt (mem_filter.mpr ⟨hj, h⟩)) (hmin j hj)
        simp [h]
      rw [he, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add ?_ hrest).trans
      (show (f i - c) * C + (B - f i) * C ≤ (B - c) * C by linarith))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hci)]
    exact mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hci)

private lemma phase_gap {α β q d : ℝ} {a : ℤ} (hd : 0 < d) (hq : 1600 ≤ q)
    (hdq : d < q - 1) (ha : a.natAbs = 1) (halpha : 4*α = (a:ℝ)/q + β)
    (hbeta : |β| ≤ 1/q^2) :
    2 ≤ ‖expCircle (α * (d*2)) - 1‖ * (1.001*q/d) := by
  have hq0 : 0 < q := by linarith
  have ha' : |(a:ℝ)| = 1 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, ha]
    norm_num
  have hu : |4*α| ≤ 1/q + 1/q^2 := by
    rw [halpha]
    refine (abs_add_le _ _).trans (add_le_add ?_ hbeta)
    rw [abs_div, ha', abs_of_pos hq0]
  have hl : 1/q - 1/q^2 ≤ |4*α| := by
    have h := abs_add_le (4*α) (-β)
    rw [halpha, add_neg_cancel_right, abs_div, ha', abs_of_pos hq0, abs_neg] at h
    rw [halpha]
    linarith only [h, hbeta]
  have hu' : |4*α*d| ≤ 1 := by
    rw [abs_mul, abs_of_pos hd]
    refine (mul_le_mul hu hdq.le hd.le (by positivity)).trans ?_
    field_simp
    nlinarith
  have hl' : 1 ≤ |4*α*d| * (1.001*q/d) := by
    rw [abs_mul, abs_of_pos hd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hd.le)
      (by positivity : 0 ≤ 1.001*q/d))
    field_simp
    nlinarith
  let t := 4*α*d
  have he : expCircle (α * (d*2)) = Complex.exp (Complex.I * ((Real.pi * t : ℝ) : ℂ)) := by
    unfold expCircle t
    congr 1
    push_cast
    ring
  have hsin : |t| ≤ |Real.sin (Real.pi * t / 2)| := by
    rw [show Real.pi * t / 2 = Real.pi / 2 * t by ring]
    change |t| ≤ 1 at hu'
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hu' ⊢
      exact (Real.le_sin_mul ht hu').trans (le_abs_self _)
    · rw [abs_of_nonpos ht] at hu' ⊢
      have h := Real.le_sin_mul (neg_nonneg.mpr ht) hu'
      rw [mul_neg, Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hmul := mul_le_mul_of_nonneg_right hsin (by positivity : 0 ≤ 1.001*q/d)
  change 1 ≤ |t| * (1.001*q/d) at hl'
  linarith only [hmul, hl']

private def window (x V : ℝ) (d : ℕ) :=
  (TypeIOuterDAssembly.fullInnerSupport x d).filter (fun w => w ≤ ⌊V⌋₊)

private lemma mem_window {x V : ℝ} {d w : ℕ} : w ∈ window x V d ↔
    (0 < w ∧ w ≤ ⌊x⌋₊) ∧ (0 < d ∧ d ≤ ⌊x⌋₊) ∧ d*w ≤ ⌊x⌋₊ ∧ d.Coprime 2 ∧
    Odd w ∧ x / 4 < (d : ℝ) * w ∧ (d : ℝ) * w < x ∧ w ≤ ⌊V⌋₊ := by
  have hm : (d, w) ∈ (Ioc 0 ⌊x⌋₊).product (Ioc 0 ⌊x⌋₊) ↔
      d ∈ Ioc 0 ⌊x⌋₊ ∧ w ∈ Ioc 0 ⌊x⌋₊ := Finset.mem_product
  simp only [window, TypeIOuterDAssembly.fullInnerSupport, eta0VaughanOpenOddPairs,
    mem_filter, mem_Ioc, hm, Nat.cast_mul, Nat.coprime_two_right]
  tauto

private lemma window_run (x V : ℝ) (d : ℕ) : oddRun (window x V d) := by
  constructor
  · intro i h
    exact (mem_window.mp h).2.2.2.2.1
  intro i hi k hk j hj hij hjk
  obtain ⟨⟨hi0, _⟩, hd, _, hdc, _, hiL, _, _⟩ := mem_window.mp hi
  obtain ⟨⟨_, hkx⟩, _, hdk, _, _, _, hkU, hkV⟩ := mem_window.mp hk
  refine mem_window.mpr ⟨⟨hi0.trans_le hij, hjk.trans hkx⟩, hd,
    (Nat.mul_le_mul_left _ hjk).trans hdk, hdc, hj, hiL.trans_le ?_,
    lt_of_le_of_lt ?_ hkU, hjk.trans hkV⟩
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjk) (Nat.cast_nonneg _)

private def hill (L u : ℝ) :=
  u * (4 * max 0 (Real.log 2 - |Real.log 2 + u - L|))

private lemma hill_order {L u v w : ℝ} (hL : 2 * Real.log 2 ≤ L)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ L) :
    hill L u ≤ hill L v ∨ hill L w ≤ hill L v := by
  unfold hill
  rcases le_total (Real.log 2 + v) L with h | h
  · left
    rw [abs_of_nonpos (show Real.log 2 + u - L ≤ 0 by linarith),
      abs_of_nonpos (show Real.log 2 + v - L ≤ 0 by linarith)]
    refine mul_le_mul huv ?_ (by positivity) (hu.trans huv)
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by norm_num)
  right
  rw [abs_of_nonneg (show 0 ≤ Real.log 2 + v - L by linarith),
    abs_of_nonneg (show 0 ≤ Real.log 2 + w - L by linarith),
    max_eq_right (show 0 ≤ Real.log 2 - (Real.log 2 + w - L) by linarith),
    max_eq_right (show 0 ≤ Real.log 2 - (Real.log 2 + v - L) by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hvw)
    (show 0 ≤ v + w - L by linarith)]

private lemma log_range {x V : ℝ} {d w : ℕ} (h : w ∈ window x V d) :
    0 ≤ Real.log w ∧ Real.log w ≤ Real.log x - Real.log d ∧ Real.log w ≤ Real.log V := by
  obtain ⟨⟨hw, _⟩, ⟨hd, _⟩, _, _, _, _, hdx, hwV⟩ := mem_window.mp h
  have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w from hw)
  have hw0 : 0 < (w : ℝ) := by positivity
  have hd0 : 0 < (d : ℝ) := by positivity
  have hV0 : 0 ≤ V := by
    by_contra! hn
    rw [Nat.floor_of_nonpos hn.le] at hwV
    omega
  refine ⟨Real.log_nonneg hw1, ?_, Real.log_le_log hw0 ((Nat.le_floor_iff hV0).mp hwV)⟩
  have hlog := Real.log_le_log (mul_pos hd0 hw0) hdx.le
  rw [Real.log_mul hd0.ne' hw0.ne'] at hlog
  linarith

private lemma layer_run {x V : ℝ} {d : ℕ} (hL : 2 * Real.log 2 ≤ Real.log x - Real.log d)
    (r : ℝ) :
    oddRun ((window x V d).filter (fun w => r < hill (Real.log x - Real.log d) (Real.log w))) := by
  have hs := window_run x V d
  refine ⟨fun i hi => hs.1 i (mem_filter.mp hi).1, ?_⟩
  intro i hi k hk j hj hij hjk
  obtain ⟨hi, hri⟩ := mem_filter.mp hi
  obtain ⟨hk, hrk⟩ := mem_filter.mp hk
  have hm := hs.2 i hi k hk j hj hij hjk
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (mem_window.mp hi).1.1
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (mem_window.mp hm).1.1
  have h1 := Real.log_le_log hi0 (by exact_mod_cast hij : (i : ℝ) ≤ j)
  have h2 := Real.log_le_log hj0 (by exact_mod_cast hjk : (j : ℝ) ≤ k)
  refine mem_filter.mpr ⟨hm, ?_⟩
  exact (hill_order hL (log_range hi).1 h1 h2 (log_range hk).2.1).elim
    (fun h => hri.trans_le h) (fun h => hrk.trans_le h)

private lemma summand {x α V : ℝ} {d w : ℕ} (hx : 0 < x) (h : w ∈ window x V d) :
    (Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d*w) =
      (hill (Real.log x - Real.log d) (Real.log w) : ℂ) * expCircle (α * ((d:ℝ)*w)) := by
  obtain ⟨⟨hw, _⟩, ⟨hd, _⟩, _, hdc, hwo, _, _, _⟩ := mem_window.mp h
  have hcop : (d*w).Coprime 2 := Nat.coprime_mul_iff_left.mpr ⟨hdc, hwo.coprime_two_right⟩
  have hd0 : 0 < (d : ℝ) := by positivity
  have hw0 : 0 < (w : ℝ) := by positivity
  have hp := div_pos (mul_pos hd0 hw0) hx
  have he : Real.log (2 * ((d:ℝ) * w / x)) =
      Real.log 2 + Real.log w - (Real.log x - Real.log d) := by
    rw [Real.log_mul (by norm_num) hp.ne', Real.log_div (mul_pos hd0 hw0).ne' hx.ne',
      Real.log_mul hd0.ne' hw0.ne']
    ring
  rw [eta0VaughanTest, if_pos hcop, Nat.cast_mul, eta0, if_pos hp, he, hill]
  simp only [Complex.ofReal_mul]
  ring

theorem short {x α beta V : ℝ} {d q : ℕ} {a : ℤ}
    (hd : 1 ≤ d) (hV : 40 ≤ V) (hq : 1600 ≤ q)
    (hdq : (d:ℝ) < (q:ℝ)-1) (hdx : 4*(d:ℝ) ≤ x) (ha : a.natAbs = 1)
    (halpha : 4*α = (a:ℝ)/q + beta) (hbeta : |beta| ≤ 1/(q:ℝ)^2) :
    ‖∑ w ∈ (TypeIOuterDAssembly.fullInnerSupport x d).filter (fun w => w ≤ ⌊V⌋₊),
      ((Real.log (w:ℝ):ℂ) * eta0VaughanTest x α (d*w))‖ ≤
      2.81 * (q:ℝ) / d * Real.log V := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hdx
  have hL : 2 * Real.log 2 ≤ Real.log x - Real.log d := by
    have hm := Real.log_le_log (by positivity) hdx
    rw [Real.log_mul (by norm_num) hd0.ne', show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hm
    norm_num at hm
    linarith
  let C := 1.001 * (q:ℝ) / d
  let B := 4 * Real.log 2 * Real.log V
  let p (w : ℕ) := expCircle (α * ((d:ℝ)*w))
  let f (w : ℕ) := hill (Real.log x - Real.log d) (Real.log w)
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hv := Real.log_nonneg (by linarith : 1 ≤ V)
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hRun (s : Finset ℕ) (hs : oddRun s) : ‖∑ i ∈ s, p i‖ ≤ C := by
    refine run_sum p (expCircle (α * ((d:ℝ)*2))) ?_ ?_ hc
      (phase_gap hd0 (by exact_mod_cast hq) hdq ha halpha hbeta) s hs
    · intro n
      simp [p, expCircle, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    · intro n
      unfold p expCircle
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hf (i) (hi : i ∈ window x V d) : 0 ≤ f i ∧ f i ≤ B := by
    obtain ⟨hu, _, hvu⟩ := log_range hi
    unfold f hill B
    refine ⟨by positivity, ?_⟩
    rw [mul_comm (4 * Real.log 2)]
    refine mul_le_mul hvu ?_ (by positivity) hv
    exact mul_le_mul_of_nonneg_left (max_le h2 (sub_le_self _ (abs_nonneg _))) (by norm_num)
  have H := layer_sum p f hc (window x V d) 0 hb hf (hRun _ (window_run x V d))
    (fun r _ => hRun _ (layer_run hL r))
  simp only [sub_zero] at H
  have he : (∑ w ∈ window x V d,
      ((Real.log (w:ℝ):ℂ) * eta0VaughanTest x α (d*w))) =
      ∑ w ∈ window x V d, (f w : ℂ) * p w := sum_congr rfl (fun _ hw => summand hx hw)
  rw [show (TypeIOuterDAssembly.fullInnerSupport x d).filter (fun w => w ≤ ⌊V⌋₊) =
    window x V d from rfl, he]
  refine H.trans ?_
  calc
    B * C = (4 * 1.001 * Real.log 2) * ((q:ℝ) / d * Real.log V) := by unfold B C; ring
    _ ≤ 2.81 * ((q:ℝ) / d * Real.log V) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_lt_d9]) (by positivity)
    _ = _ := by ring

end UnitShort
end

section
open TaoFivePrimes Finset
open TaoFivePrimes.TypeIOuterDAssembly
noncomputable section
namespace UnitRow

lemma oddHarmonic (z : ℝ) (hz : 40 ≤ z)
    (s : Finset ℕ) (hs : ∀ d ∈ s, d.Coprime 2 ∧ z < d ∧ (d:ℝ) ≤ 4*z) :
    ∑ d ∈ s, 1 / (d:ℝ) ≤ 0.74 := by
  have telescoping (t : Finset ℕ) (ht : ∀ d ∈ t, d.Coprime 2 ∧ z < d) (b : ℝ)
      (hb : z - 2 ≤ b) (hu : ∀ d ∈ t, (d:ℝ) ≤ b) :
      2 * (∑ d ∈ t, 1 / (d:ℝ)) ≤ Real.log b - Real.log (z-2) := by
    induction t using Finset.induction_on_max generalizing b with
    | empty =>
      simpa using Real.log_le_log (show 0 < z-2 by linarith) hb
    | @insert m t hmax ih =>
      have hm := (ht m (mem_insert_self _ _)).2
      have hm' : (2:ℝ) < m := by linarith
      have hodd := Nat.coprime_two_right.mp (ht m (mem_insert_self _ _)).1
      have hl := Real.log_le_sub_one_of_pos
        (show 0 < ((m:ℝ)-2)/m by apply div_pos <;> linarith)
      rw [Real.log_div (by linarith) (by linarith)] at hl
      have hstep : ((m:ℝ)-2)/m = 1 - 2*(1/(m:ℝ)) := by
        have : (m:ℝ) ≠ 0 := by linarith
        field_simp
      rw [hstep] at hl
      have hlast := Real.log_le_log (by linarith : (0:ℝ) < m) (hu m (mem_insert_self _ _))
      have hpre := ih (fun d hd => ht d (mem_insert_of_mem hd)) ((m:ℝ)-2) (by linarith) (by
        intro d hd
        have hdodd := Nat.coprime_two_right.mp (ht d (mem_insert_of_mem hd)).1
        have hlt := hmax d hd
        obtain ⟨i,hi⟩ := hdodd
        obtain ⟨j,hj⟩ := hodd
        rw [le_sub_iff_add_le]
        exact_mod_cast (show d + 2 ≤ m by omega))
      rw [sum_insert (show m ∉ t from fun h => lt_irrefl m (hmax m h))]
      linarith
  have hz' : 0 < z := by linarith
  have h := telescoping s (fun d hd => ⟨(hs d hd).1,(hs d hd).2.1⟩) (4*z) (by linarith)
    (fun d hd => (hs d hd).2.2)
  have hl := Real.log_le_sub_one_of_pos (show 0 < z/(z-2) by exact div_pos hz' (by linarith))
  have hq : z/(z-2) ≤ 1.06 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rw [Real.log_div hz'.ne' (by linarith)] at hl
  rw [Real.log_mul (by norm_num) hz'.ne',show (4:ℝ) = 2*2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at h
  linarith [Real.log_two_lt_d9]

def L (x α : ℝ) (d : ℕ) (s : Finset ℕ) : ℂ :=
  ∑ w ∈ s, (Real.log (w:ℝ) : ℂ) * eta0VaughanTest x α (d*w)

def C (x α : ℝ) (d : ℕ) (c : ℂ) : ℂ :=
  c * (Real.log d : ℂ) * (∑ w ∈ fullInnerSupport x d, eta0VaughanTest x α (d*w))

def row (x α : ℝ) (d : ℕ) (c : ℂ) (n : ℤ) : ℂ :=
  (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + c * (Real.log d : ℂ)) *
      (eta0 (d * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
      expCircle (α * d * ((2 * n + 1 : ℤ) : ℝ))

lemma inner {x : ℝ} (hx : 0 < x) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) (ho : d.Coprime 2) (c : ℂ) :
    ∑' n : ℤ, row x α d c n = L x α d (fullInnerSupport x d) + C x α d c := by
  let S := fullInnerSupport x d
  let j (w : ℕ) : ℤ := w / (2 : ℕ)
  have val (w : ℕ) (hw : w ∈ S) : 2 * j w + 1 = (w:ℤ) := by
    obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp
      (mem_filter.mp (mem_filter.mp hw).2).2.2.2.1
    dsimp [j]
    omega
  have away (n : ℤ) (hn : n ∉ S.image j) : row x α d c n = 0 := by
    let t := (d:ℝ) * ((2*n+1:ℤ) : ℝ) / x
    have ht : eta0 t = 0 := by
      unfold eta0
      split_ifs with ht
      · suffices h : Real.log 2 ≤ |Real.log (2*t)| by rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
        by_contra! hab
        have hhigh : t < 1 := by
          by_contra! h
          exact (not_le.mpr hab) ((Real.log_le_log (by norm_num : (0:ℝ)<2)
            (show 2 ≤ 2*t by linarith)).trans (le_abs_self _))
        have hlow : 1/4 < t := by
          by_contra! h
          have hlog := Real.log_le_log (by positivity : 0 < 2*t) (show 2*t ≤ (2:ℝ)⁻¹ by linarith)
          rw [Real.log_inv] at hlog
          linarith [(abs_lt.mp hab).1]
        have hpos : 0 < 2*n+1 := by
          by_contra! h
          have hw : ((2*n+1:ℤ):ℝ) ≤ 0 := by exact_mod_cast h
          exact (not_le.mpr ht) (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hw) hx.le)
        let w := (2*n+1).toNat
        have he : (w:ℤ) = 2*n+1 := Int.toNat_of_nonneg hpos.le
        have hr : ((2*n+1:ℤ) : ℝ) = w := by exact_mod_cast he.symm
        unfold t at hhigh hlow
        rw [hr,div_lt_iff₀ hx,one_mul] at hhigh
        rw [hr,lt_div_iff₀ hx] at hlow
        have hdx : d*w ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hhigh.le)
        have hw : w ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨by omega,(Nat.le_mul_of_pos_left w hd).trans hdx⟩
        apply hn
        refine mem_image.mpr ⟨w,?_,by dsimp [j]; omega⟩
        refine mem_filter.mpr ⟨hw,mem_filter.mpr ⟨mem_product.mpr ⟨?_,hw⟩,hdx,ho,?_,?_,?_⟩⟩
        · exact mem_Ioc.mpr ⟨hd,(Nat.le_mul_of_pos_right d (by omega : 0 < w)).trans hdx⟩
        · exact Nat.coprime_two_right.mpr ⟨n.toNat,by omega⟩
        · push_cast; linarith
        · push_cast; exact hhigh
      · rfl
    unfold row
    change eta0 ((d:ℝ) * ((2*n+1:ℤ) : ℝ) / x) = 0 at ht
    rw [ht,Complex.ofReal_zero,mul_zero,zero_mul]
  rw [tsum_eq_sum away, sum_image (by
    intro i hi k hk h
    have hi' := val i hi
    have hk' := val k hk
    change j i = j k at h
    omega)]
  unfold L C
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hodd := (mem_filter.mp (mem_filter.mp hw).2).2.2.2.1
  rw [row,val w hw,eta0VaughanTest,if_pos (ho.mul_left hodd)]
  push_cast
  rw [← mul_assoc α]
  ring

end UnitRow
end
end

section
open TaoFivePrimes Finset
open TaoFivePrimes.TypeIOuterDAssembly
noncomputable section
namespace UnitRow

-- For rows with no logarithmic term, either sign suffices after taking a maximum.
lemma chooseSign (l b : ℂ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ‖l + b‖ ≤ ‖l + ε*b‖ ∧ ‖b‖ ≤ ‖l + ε*b‖ := by
  have h := norm_sub_le (l+b) (l-b)
  rw [show l+b-(l-b) = 2*b by ring,norm_mul,Complex.norm_ofNat] at h
  rcases le_total ‖l-b‖ ‖l+b‖ with hle|hle
  · exact ⟨1,norm_one,by rw [one_mul],by rw [one_mul]; linarith⟩
  · refine ⟨-1,by simp,?_,?_⟩
    · simpa [sub_eq_add_neg] using hle
    · rw [neg_one_mul,← sub_eq_add_neg]; linarith

lemma truncate (x α U V : ℝ) (d : ℕ) (hV : 40 ≤ V) (b : ℂ) (B E : ℝ)
    (h₁ : ‖L x α d (fullInnerSupport x d) + b‖ ≤ B) (h₂ : ‖b‖ ≤ B)
    (herr : ‖L x α d ((fullInnerSupport x d).filter fun w => w ≤ ⌊V⌋₊)‖ ≤ E) :
    ‖(if d ≤ ⌊U⌋₊ then L x α d (fullInnerSupport x d)
      else L x α d (transferredInnerSupport x V d)) + b‖ ≤ B +
        if x/(4*V) < d ∧ (d:ℝ) ≤ 4*(x/(4*V)) then E else 0 := by
  have hV0 : 0 < V := by linarith
  have hE := (norm_nonneg _).trans herr
  have hb : B ≤ B + if x/(4*V) < d ∧ (d:ℝ) ≤ 4*(x/(4*V)) then E else 0 :=
    le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl)
  by_cases hdu : d ≤ ⌊U⌋₊
  · rw [if_pos hdu]; exact h₁.trans hb
  rw [if_neg hdu]
  by_cases hlo : x/(4*V) < (d:ℝ)
  · by_cases hhi : (d:ℝ) ≤ 4*(x/(4*V))
    · rw [if_pos ⟨hlo,hhi⟩]
      have hs : L x α d (transferredInnerSupport x V d) +
          L x α d ((fullInnerSupport x d).filter fun w => w ≤ ⌊V⌋₊) =
          L x α d (fullInnerSupport x d) := by
        unfold L transferredInnerSupport
        simpa only [not_lt] using sum_filter_add_sum_filter_not (fullInnerSupport x d)
          (fun w => ⌊V⌋₊ < w) (fun w => (Real.log (w:ℝ) : ℂ) * eta0VaughanTest x α (d*w))
      rw [← hs] at h₁
      let l := L x α d (transferredInnerSupport x V d)
      let r := L x α d ((fullInnerSupport x d).filter fun w => w ≤ ⌊V⌋₊)
      calc
        ‖l + b‖ = ‖(l+r+b)-r‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h₁ herr)
    · have hl : x < d * V := by
        have he : 4*(x/(4*V)) = x/V := by field_simp
        rw [he] at hhi
        exact (div_lt_iff₀ hV0).mp (not_le.mp hhi)
      have hempty : transferredInnerSupport x V d = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hh⟩ := mem_filter.mp hw
        have hw' := Nat.lt_of_floor_lt hh
        have hdx := (mem_filter.mp (mem_filter.mp hw).2).2.2.2.2.2
        push_cast at hdx
        exact (not_le.mpr hl) ((mul_le_mul_of_nonneg_left hw'.le (Nat.cast_nonneg d)).trans hdx.le)
      rw [hempty,show L x α d ∅ = 0 by simp [L],zero_add]
      exact h₂.trans hb
  · have hlow := (le_div_iff₀ (show 0 < 4 * V by positivity)).mp (not_lt.mp hlo)
    have hfull : transferredInnerSupport x V d = fullInnerSupport x d := by
      apply filter_true_of_mem
      intro w hw
      have hdx := (mem_filter.mp (mem_filter.mp hw).2).2.2.2.2.1
      push_cast at hdx
      by_contra! hn
      have hle := (Nat.le_floor_iff hV0.le).mp hn
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)
      linarith
    rw [hfull]
    exact h₁.trans hb

theorem first (x α β U V : ℝ) (a : ℤ) (q : ℕ)
    (ha : a.natAbs = 1) (hα : 4 * α = (a : ℝ)/q + β) (hβ : |β| ≤ 1/(q:ℝ)^2)
    (hU : 40 ≤ U) (hV : 40 ≤ V) (hUx : U < x) (hVx : V < x)
    (hUV : U * V ≤ x / 4) (hUV2 : x ≤ U * V ^ 2) (hUVq : U*V < (q:ℝ)-1)
    (hshort : ∀ d ∈ theorem51Divisors U V,
      ‖L x α d ((fullInnerSupport x d).filter fun w => w ≤ ⌊V⌋₊)‖ ≤
        2.81 * (q:ℝ) / d * Real.log V) :
    ‖smoothedExpSum eta0 2 x α‖ ≤ (96 / Real.pi ^ 2) * (x / (x / q) ^ 2) *
      Real.log (4*x) * Real.log (4 * Real.exp 1 * q / Real.pi) +
      2.1 * q * Real.log V + theorem51TypeII x α U V := by
  have hx : 0 < x := by linarith
  have hV0 : 0 < V := by linarith
  let S := theorem51Divisors U V
  let z := x/(4*V)
  have hz : 40 ≤ z := by
    apply hU.trans
    exact (le_div_iff₀ (show 0 < 4*V by positivity)).mpr (by linarith)
  obtain ⟨c,hc,hs⟩ := theorem51_vaughan_split_repaired x α U V hU hV hUx hVx hUV hUV2
  choose ε he he₁ he₂ using
    fun d : ℕ => chooseSign (L x α d (fullInnerSupport x d)) (C x α d (c d))
  let c' := fun d => ε d * c d
  have hc' : ∀ d ∈ S, ‖c' d‖ ≤ 1 := by
    intro d hd
    simpa [c',norm_mul,he] using hc d hd
  have hmain := theorem51_typeI_bound x α β U V a q c' hU hV hUV hUVq ha hc' hα hβ
  let p := fun d : ℕ => z < (d:ℝ) ∧ (d:ℝ) ≤ 4*z
  have hp : (∑ d ∈ S, if p d then 2.81 * q / (d:ℝ) * Real.log V else 0) ≤
      2.1 * q * Real.log V := by
    have ho := oddHarmonic z hz (S.filter p) (fun d hd =>
      ⟨(mem_filter.mp (mem_filter.mp hd).1).2,(mem_filter.mp hd).2⟩)
    have hlog := Real.log_nonneg (show 1 ≤ V by linarith)
    rw [← sum_filter]
    calc
      _ = 2.81 * q * Real.log V * (∑ d ∈ S.filter p, 1/(d:ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2.81 * q * Real.log V * 0.74 := mul_le_mul_of_nonneg_left ho (by positivity)
      _ ≤ _ := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hlog]
  refine hs.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add hmain hp)
  unfold theorem51TypeI
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hodd := (mem_filter.mp hd).2
  change _ ≤ ‖∑' n : ℤ, row x α d (c' d) n‖ + _
  rw [inner hx α hd1 hodd,show C x α d (c' d) = ε d * C x α d (c d) by
    simp only [C,c',mul_assoc]]
  exact truncate x α U V d hV _ _ _ (he₁ d) (he₂ d) (hshort d hd)

end UnitRow
end
end

noncomputable section
namespace UnitScale
open Finset TaoFivePrimes

set_option maxHeartbeats 1400000

def raw (x α U V W : ℝ) : ℂ :=
  ∑' d : ℕ, ∑' w : ℕ,
    if U < (d : ℝ) ∧ V < (w : ℝ) ∧ d.Coprime 2 ∧ w.Coprime 2
        ∧ x / (2 * W) ≤ (d : ℝ) ∧ (d : ℝ) ≤ x / W
        ∧ W / 2 ≤ (w : ℝ) ∧ (w : ℝ) ≤ W then
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ((theorem51Centered V w : ℝ) : ℂ) * expCircle (α * d * w)
    else 0

private def slab (A u v : ℝ) : Finset ℕ :=
  (range (⌊v⌋₊ + 1)).filter fun n =>
    A < (n : ℝ) ∧ n.Coprime 2 ∧ u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v

private lemma mem_slab {A u v : ℝ} {n : ℕ} :
    n ∈ slab A u v ↔ A < (n : ℝ) ∧ n.Coprime 2 ∧ u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v := by
  rw [slab, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2.2), h⟩⟩

private lemma raw_eq (x α U V W : ℝ) :
    raw x α U V W =
      ∑ p ∈ (slab U (x/(2*W)) (x/W)).product (slab V (W/2) W),
        ((theorem51Centered V p.2 : ℝ) : ℂ) * ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) *
          expCircle (α * (p.2 * p.1)) := by
  let I := slab V (W/2) W
  let J := slab U (x/(2*W)) (x/W)
  let g (d w : ℕ) :=
    ((theorem51Centered V w : ℝ) : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      expCircle (α * (w * d))
  rw [product_eq_sprod, sum_product]
  calc
    raw x α U V W = ∑' d, ∑' w, if d ∈ J ∧ w ∈ I then g d w else 0 := by
      refine tsum_congr fun d => tsum_congr fun w => ?_
      simp only [I,J,mem_slab]
      split_ifs
      · unfold g
        rw [mul_comm ((ArithmeticFunction.moebius d : ℤ) : ℂ),
          show α * d * w = α * ((w : ℝ) * d) by ring]
      · tauto
      · tauto
      · rfl
    _ = ∑ d ∈ J, ∑ w ∈ I, g d w := by
      rw [tsum_eq_sum (s := J) (fun d hd => ?_)]
      · refine sum_congr rfl fun d hd => ?_
        rw [tsum_eq_sum (s := I) (fun w hw => ?_)]
        · exact sum_congr rfl fun w hw => if_pos ⟨hd, hw⟩
        · simp [hw]
      · simp [hd]

/-- Odd integers give at most one sample per two units, plus one endpoint. -/
private lemma card_slab {A u v : ℝ} (huv : u ≤ v) :
    ((slab A u v).card : ℝ) ≤ (v-u)/2 + 1 := by
  let s := slab A u v
  change (s.card : ℝ) ≤ _
  by_cases h : s.Nonempty
  · let a := s.min' h
    let b := s.max' h
    have ha : a ∈ s := min'_mem s h
    have hb : b ∈ s := max'_mem s h
    have odd' (n) (hn : n ∈ s) : n % 2 = 1 :=
      Nat.odd_iff.mp (Nat.coprime_two_right.mp (mem_slab.mp hn).2.1)
    have hcard : s.card ≤ (Icc (a/2) (b/2)).card := by
      refine card_le_card_of_injOn (fun n => n/2) (fun n hn => ?_) ?_
      · have h1 : a ≤ n := min'_le s n hn
        have h2 : n ≤ b := le_max' s n hn
        exact mem_Icc.mpr ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
      · intro i hi j hj he
        have hoi := odd' i hi
        have hoj := odd' j hj
        change i / 2 = j / 2 at he
        omega
    rw [Nat.card_Icc] at hcard
    have hab : a ≤ b := min'_le s b hb
    have hao := odd' a ha
    have hbo := odd' b hb
    have hcount : 2 * s.card + a ≤ b + 2 := by omega
    have hreal : 2 * (s.card : ℝ) + a ≤ b + 2 := by exact_mod_cast hcount
    linarith only [hreal, (mem_slab.mp ha).2.2.1, (mem_slab.mp hb).2.2.2]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    linarith

/-- No wraparound of j·4α up to 3q/4, since the numerator is a unit. -/
private lemma gap {α β : ℝ} {a : ℤ} {q : ℕ} (hq : 1600 ≤ q)
    (ha : a.natAbs = 1) (halpha : 4 * α = (a : ℝ) / q + β)
    (hbeta : |β| ≤ 1 / (q : ℝ)^2) (j : ℕ) (hj : 1 ≤ j)
    (hj' : (j : ℝ) ≤ 3 * q / 4) :
    1 / (1.01 * (q : ℝ)) ≤ ‖((4 * (j : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq' : (1600:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hab : |(a : ℝ) / q| = 1 / (q : ℝ) := by
    rw [abs_div, abs_of_pos hq0]
    rcases (show a = 1 ∨ a = -1 by omega) with h|h <;> norm_num [h]
  have hlo : 1 / (1.01 * (q:ℝ)) ≤ |4 * α| := by
    rw [halpha]
    have h1 := abs_add_le ((a : ℝ) / q + β) (-β)
    rw [add_neg_cancel_right, abs_neg, hab] at h1
    have h2 : 1 / (1.01 * (q:ℝ)) + 1 / (q:ℝ)^2 ≤ 1 / (q:ℝ) := by
      field_simp
      linarith
    linarith only [h1,h2,hbeta]
  have hhi : |4 * α| ≤ 1 / (q:ℝ) + 1 / (q:ℝ)^2 := by
    rw [halpha]
    exact (abs_add_le _ _).trans (add_le_add hab.le hbeta)
  have hmul : |4 * (j:ℝ) * α| = j * |4 * α| := by
    rw [show 4 * (j:ℝ) * α = (j:ℝ) * (4 * α) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg j)]
  rw [UnitAddCircle.norm_eq]
  generalize round (4 * (j:ℝ) * α) = z
  by_cases hz : z = 0
  · rw [hz, Int.cast_zero, sub_zero, hmul]
    exact hlo.trans (le_mul_of_one_le_left (abs_nonneg _) hj1)
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have habz : (1:ℤ) ≤ |z| := by
      rcases lt_or_gt_of_ne hz with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast habz
  have hu : |4 * (j:ℝ) * α| + 1 / (1.01 * (q:ℝ)) ≤ 1 := by
    rw [hmul]
    have h := mul_le_mul hj' hhi (abs_nonneg _) (by positivity)
    refine (add_le_add h le_rfl).trans ?_
    field_simp
    linarith only [hq']
  rw [abs_sub_comm]
  exact (show 1 / (1.01 * (q:ℝ)) ≤ |(z:ℝ)| - |4 * (j:ℝ) * α| by
    linarith only [hz1, hu]).trans (abs_sub_abs_le_abs_sub _ _)

private lemma coefficient_bound {x W V U : ℝ} (hW : 40 ≤ W) (hxW : 40 ≤ x/W) :
    Real.sqrt (∑ w ∈ slab V (W/2) W, ‖((theorem51Centered V w : ℝ) : ℂ)‖ ^ 2) *
    Real.sqrt (∑ d ∈ slab U (x/(2*W)) (x/W), ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ^ 2)
      ≤ (1.1/8) * Real.sqrt x * Real.log W := by
  have hW0 : 0 < W := by linarith
  have hx : 0 < x := by linarith [(le_div_iff₀ hW0).mp hxW]
  have hlog := Real.log_nonneg (by linarith : 1 ≤ W)
  have hdiv : x/(2*W) = x/W/2 := by ring
  have he : x/(2*W) ≤ x/W := by rw [hdiv]; linarith
  have hA : (∑ w ∈ slab V (W/2) W, ‖((theorem51Centered V w : ℝ) : ℂ)‖ ^ 2)
      ≤ (1.1 * W / 4) * ((1/2) * Real.log W)^2 := by
    calc
      _ ≤ ∑ _w ∈ slab V (W/2) W, ((1/2) * Real.log W)^2 := by
        refine sum_le_sum fun w hw => ?_
        obtain ⟨hw1,hw2⟩ := (mem_slab.mp hw).2.2
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_theorem51Centered_le V w).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hw2) (by norm_num))) 2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [hW, card_slab (A := V) (show W/2 ≤ W by linarith)]
  have hB : (∑ d ∈ slab U (x/(2*W)) (x/W), ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ^ 2)
      ≤ 1.1 * (x/W) / 4 := by
    calc
      _ ≤ ∑ _d ∈ slab U (x/(2*W)) (x/W), (1:ℝ) := by
        refine sum_le_sum fun d hd => ?_
        rw [Complex.norm_intCast]
        have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        simpa using pow_le_pow_left₀ (abs_nonneg _) hμ 2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        linarith only [hxW,hdiv,card_slab (A := U) he]
  rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), Real.sqrt_le_iff]
  refine ⟨by positivity, (mul_le_mul hA hB (by positivity) (by positivity)).trans ?_⟩
  simp only [mul_pow, Real.sq_sqrt hx.le]
  apply le_of_eq
  field_simp
  ring

private lemma frequencies {x W U α β : ℝ} {a : ℤ} {q : ℕ}
    (hq : 1600 ≤ q) (hW : 0 < W) (hL : x / q ≤ W) (ha : a.natAbs = 1)
    (halpha : 4 * α = (a : ℝ) / q + β) (hbeta : |β| ≤ 1 / (q:ℝ)^2) :
    ∀ d ∈ slab U (x/(2*W)) (x/W), ∀ e ∈ slab U (x/(2*W)) (x/W), d ≠ e →
      1 / (1.01 * (q : ℝ)) ≤
        |(2 * α * d - 2 * α * e) - round (2 * α * d - 2 * α * e)| := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu : x/W ≤ q := (div_le_iff₀ hW).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hq0).mp hL)
  have hdiv : x/(2*W) = x/W/2 := by ring
  have key (d : ℕ) (hd : d ∈ slab U (x/(2*W)) (x/W))
      (e : ℕ) (he : e ∈ slab U (x/(2*W)) (x/W)) (hlt : e < d) :
      1 / (1.01 * (q:ℝ)) ≤ ‖((2 * α * d - 2 * α * e : ℝ) : AddCircle (1:ℝ))‖ := by
    have hd' := mem_slab.mp hd
    have he' := mem_slab.mp he
    have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp hd'.2.1)
    have hp := Nat.odd_iff.mp (Nat.coprime_two_right.mp he'.2.1)
    let j := (d-e)/2
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hdj : (d:ℝ) = (e:ℝ) + 2*j := by
      exact_mod_cast (show d = e + 2*j by dsimp [j]; omega)
    have hjq : (j:ℝ) ≤ q/4 := by linarith only [hdj,hd'.2.2.2,he'.2.2.1,hdiv,hu]
    rw [show 2 * α * d - 2 * α * e = 4 * (j:ℝ) * α by rw [hdj]; ring]
    exact gap hq ha halpha hbeta j hj (by linarith)
  intro d hd e he hne
  rw [← UnitAddCircle.norm_eq]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← neg_sub, AddCircle.coe_neg, norm_neg]
    exact key e he d hd h
  · exact key d hd e he h

/-- All odd integers in the slab occur consecutively as 2n+1. The
diameter in n, rather than the number of integers, enters the sieve. -/
private lemma interval {V W : ℝ} (hW : 40 ≤ W)
    (h : (slab V (W/2) W).Nonempty) :
    ∃ M N : ℕ, (N : ℝ) - 1 ≤ W/4 ∧
      ∀ {G : Type} [AddCommMonoid G] (f : ℕ → G),
        ∑ w ∈ slab V (W/2) W, f w = ∑ n ∈ Ioc M (M+N), f (2*n+1) := by
  let I := slab V (W/2) W
  let a := I.min' h
  let b := I.max' h
  have ha : a ∈ I := min'_mem I h
  have hb : b ∈ I := max'_mem I h
  have hab : a ≤ b := min'_le I b hb
  have ha' := mem_slab.mp ha
  have hb' := mem_slab.mp hb
  have ha0 : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith [ha'.2.2.1])
  have hao := Nat.odd_iff.mp (Nat.coprime_two_right.mp ha'.2.1)
  have hbo := Nat.odd_iff.mp (Nat.coprime_two_right.mp hb'.2.1)
  let M := a/2 - 1
  let N := b/2 - a/2 + 1
  refine ⟨M,N,?_,?_⟩
  · have hcount : 2 * (N:ℝ) + a = b + 2 := by
      exact_mod_cast (show 2 * N + a = b + 2 by dsimp [N]; omega)
    linarith only [hcount,ha'.2.2.1,hb'.2.2.2]
  intro G _ f
  symm
  refine sum_bij (fun n _ => 2*n+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    dsimp [M,N] at hn₁ hn₂
    have hl : (a:ℝ) ≤ ((2*n+1 : ℕ):ℝ) := by exact_mod_cast (show a ≤ 2*n+1 by omega)
    have hr : ((2*n+1 : ℕ):ℝ) ≤ b := by exact_mod_cast (show 2*n+1 ≤ b by omega)
    exact mem_slab.mpr ⟨ha'.1.trans_le hl,Nat.coprime_two_right.mpr ⟨n,rfl⟩,
      ha'.2.2.1.trans hl,hr.trans hb'.2.2.2⟩
  · intro i _ j _ he
    change 2*i+1 = 2*j+1 at he
    omega
  · intro w hw
    have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp (mem_slab.mp hw).2.1)
    have hl : a ≤ w := min'_le I w hw
    have hr : w ≤ b := le_max' I w hw
    refine ⟨w/2,mem_Ioc.mpr ?_,by omega⟩
    dsimp [M,N]
    constructor <;> omega

private lemma sampled {V W α D : ℝ} (hW : 40 ≤ W) (hD : 0 < D) (hD1 : D ≤ 1)
    (J : Finset ℕ) (A : ℕ → ℂ)
    (hsep : ∀ d ∈ J, ∀ e ∈ J, d ≠ e →
      D ≤ |(2 * α * d - 2 * α * e) - round (2 * α * d - 2 * α * e)|) :
    ∑ d ∈ J, ‖∑ w ∈ slab V (W/2) W, A w * expCircle (α * (w*d))‖ ^ 2 ≤
      (W/4 + D⁻¹) * ∑ w ∈ slab V (W/2) W, ‖A w‖ ^ 2 := by
  by_cases h : (slab V (W/2) W).Nonempty
  · obtain ⟨M,N,hN,hbij⟩ := interval hW h
    let a (n : ℕ) := A (2*n+1)
    let ξ (d : ℕ) := 2 * α * d
    have hsum (d : ℕ) :
        ‖∑ w ∈ slab V (W/2) W, A w * expCircle (α * (w*d))‖ =
        ‖∑ n ∈ Ioc M (M+N), a n * Helfgott.ebook (ξ d * n)‖ := by
      have hphase (n : ℕ) :
          A (2*n+1) * expCircle (α * (((2*n+1:ℕ) : ℝ)*d)) =
          expCircle (α*d) * (a n * Helfgott.ebook (ξ d * n)) := by
        rw [mul_left_comm (expCircle (α*d))]
        unfold expCircle Helfgott.ebook a ξ
        rw [← Complex.exp_add]
        push_cast
        congr 2
        ring
      have hunit : ‖expCircle (α*d)‖ = 1 := by simp [expCircle, Complex.norm_exp]
      rw [hbij]
      simp_rw [hphase]
      rw [← mul_sum, norm_mul, hunit, one_mul]
    simp_rw [hsum]
    refine (Helfgott.large_sieve_opt2_book J ξ hD hD1 hsep M N a).trans ?_
    rw [hbij]
    exact mul_le_mul_of_nonneg_right (add_le_add hN le_rfl) (by positivity)
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma bilinear {x α β U V W : ℝ} {a : ℤ} {q : ℕ}
    (hq : 1600 ≤ q) (hW : 40 ≤ W) (hL : x / q ≤ W)
    (ha : a.natAbs = 1) (halpha : 4 * α = (a : ℝ) / q + β)
    (hbeta : |β| ≤ 1 / (q : ℝ)^2) (A B : ℕ → ℂ) :
    ‖∑ p ∈ (slab U (x/(2*W)) (x/W)).product (slab V (W/2) W),
        A p.2 * B p.1 * expCircle (α * (p.2 * p.1))‖ ≤
      Real.sqrt (W/4 + 1.01*q) * (Real.sqrt (∑ w ∈ slab V (W/2) W, ‖A w‖ ^ 2) *
        Real.sqrt (∑ d ∈ slab U (x/(2*W)) (x/W), ‖B d‖ ^ 2)) := by
  have hq' : (1600:ℝ) ≤ q := by exact_mod_cast hq
  have hW0 : 0 < W := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  let I := slab V (W/2) W
  let J := slab U (x/(2*W)) (x/W)
  let T (d : ℕ) := ∑ w ∈ I, A w * expCircle (α * (w*d))
  have hD : 1 / (1.01 * (q:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := sampled (α := α) (V := V) hW (by positivity) hD J A
    (frequencies hq hW0 hL ha halpha hbeta)
  rw [one_div, inv_inv] at h
  have hsum : (∑ p ∈ J.product I, A p.2 * B p.1 * expCircle (α * (p.2 * p.1))) =
      ∑ d ∈ J, T d * B d := by
    rw [product_eq_sprod,sum_product]
    refine sum_congr rfl fun d _ => ?_
    unfold T
    rw [sum_mul]
    exact sum_congr rfl fun w _ => mul_right_comm _ _ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt J (fun d => ‖T d‖) (fun d => ‖B d‖)).trans ?_
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ W/4 + 1.01*(q:ℝ))]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)


private lemma radicals {x W q : ℝ} (hx : 0 < x) (hW : 0 < W) (hq : 0 < q) :
    Real.sqrt (W/4 + 1.01*q) * Real.sqrt x ≤
      0.5 * Real.sqrt x * Real.sqrt W + 0.30 * (x / Real.sqrt q) +
        1.17 * (x / Real.sqrt (x/q)) := by
  have hs : Real.sqrt (W/4 + 1.01*q) ≤
      0.5 * Real.sqrt W + 0.30 * Real.sqrt (x/q) + 1.17 * Real.sqrt q := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [hq, show 0 < x/q by positivity,
      Real.sq_sqrt hW.le,Real.sq_sqrt hq.le,Real.sq_sqrt (div_pos hx hq).le,
      show 0 ≤ Real.sqrt W * Real.sqrt (x/q) by positivity,
      show 0 ≤ Real.sqrt W * Real.sqrt q by positivity,
      show 0 ≤ Real.sqrt (x/q) * Real.sqrt q by positivity]
  refine (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)).trans (le_of_eq ?_)
  have hsx := Real.sqrt_pos.mpr hx
  have hA : Real.sqrt (x/q) * Real.sqrt x = x / Real.sqrt q := by
    rw [Real.sqrt_div hx.le, div_mul_eq_mul_div, Real.mul_self_sqrt hx.le]
  have hB : Real.sqrt q * Real.sqrt x = x / Real.sqrt (x/q) := by
    rw [Real.sqrt_div hx.le, div_div_eq_mul_div, eq_div_iff hsx.ne',
      mul_assoc, Real.mul_self_sqrt hx.le, mul_comm]
  rw [add_mul, add_mul, mul_assoc (0.30:ℝ), mul_assoc (1.17:ℝ), hA, hB]
  ring

theorem sharp (x α β U V W : ℝ) (a : ℤ) (q : ℕ)
    (hq : 1600 ≤ q) (hW : 40 ≤ W) (hxW : 40 ≤ x / W) (hL : x / q ≤ W)
    (ha : a.natAbs = 1) (halpha : 4 * α = (a : ℝ) / q + β)
    (hbeta : |β| ≤ 1 / (q : ℝ) ^ 2) :
    ‖raw x α U V W‖ ≤ (1.1 / 8) *
      (0.5 * Real.sqrt x * Real.sqrt W + 0.30 * (x / Real.sqrt q) +
        1.17 * (x / Real.sqrt (x / q))) * Real.log W := by
  have hW0 : 0 < W := by linarith
  have hx : 0 < x := by linarith [(le_div_iff₀ hW0).mp hxW]
  have hq' : (1600:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ W)
  rw [raw_eq]
  refine (bilinear (U := U) (V := V) hq hW hL ha halpha hbeta
    (fun w => ((theorem51Centered V w : ℝ) : ℂ))
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℂ))).trans ?_
  refine (mul_le_mul_of_nonneg_left (coefficient_bound (V := V) (U := U) hW hxW)
    (by positivity)).trans ?_
  rw [← mul_assoc, mul_left_comm _ (1.1 / 8 : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radicals hx hW0 hq0) (by norm_num)) hlog

end UnitScale
end

namespace UnitIntegral

open MeasureTheory

private lemma primitive {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    HasDerivAt (fun t => a * Real.sqrt t + b * Real.log t ^ 2)
      ((a / 2 * Real.sqrt w + 2 * b * Real.log w) / w) w := by
  have hs := ((hasDerivAt_id' w).sqrt hw.ne').const_mul a
  have hl := (((hasDerivAt_id' w).log hw.ne').pow 2).const_mul b
  have hs' : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have he : (a / 2 * Real.sqrt w + 2 * b * Real.log w) / w =
      a * (1 / (2 * Real.sqrt w)) + b * (2 * Real.log w * (1 / w)) := by
    field_simp
    nlinarith only [congrArg (fun t => a*t) (Real.sq_sqrt hw.le)]
  rw [he]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.add_def] using!
    hs.add hl

private lemma integral_bound (f : ℝ → ℝ) {V Z : ℝ} (hV : 0 < V) (hZ : V ≤ Z)
    (hsupp : ∀ W, W ∉ Set.Icc V Z → f W = 0)
    (hint : IntegrableOn (fun W => f W / W) (Set.Ioi 0))
    (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ W ∈ Set.Icc V Z, f W ≤ a / 2 * Real.sqrt W + 2 * b * Real.log W) :
    (∫ W in Set.Ioi (0:ℝ), f W / W) ≤
      a * Real.sqrt Z + b * (Real.log Z ^ 2 - Real.log V ^ 2) := by
  let F := fun t => a * Real.sqrt t + b * Real.log t ^ 2
  let G := fun t => (a / 2 * Real.sqrt t + 2 * b * Real.log t) / t
  have hsub : Set.Icc V Z ⊆ Set.Ioi 0 := fun _ ht => hV.trans_le ht.1
  have heq : (∫ W in Set.Ioi (0:ℝ), f W / W) = ∫ W in Set.Icc V Z, f W / W := by
    trans ∫ W : ℝ, f W / W
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hsupp t (fun hmem => ht (hsub hmem)), zero_div]
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hsupp t ht, zero_div]
  have hcg : ContinuousOn G (Set.Icc V Z) := by
    intro t ht
    have ht' : 0 < t := hsub ht
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).add
      (continuousAt_const.mul (Real.continuousAt_log ht'.ne'))).div continuousAt_id ht'.ne'
  have hd : ∀ t ∈ Set.uIcc V Z, HasDerivAt F (G t) t := by
    rw [Set.uIcc_of_le hZ]
    exact fun t ht => primitive (hsub ht) a b
  rw [heq]
  calc
    _ ≤ ∫ W in Set.Icc V Z, G W := by
      exact setIntegral_mono_on (hint.mono_set hsub) hcg.integrableOn_Icc measurableSet_Icc
        (fun t ht => div_le_div_of_nonneg_right (h t ht) (hV.trans_le ht.1).le)
    _ = F Z - F V := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hZ]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (ContinuousOn.intervalIntegrable_of_Icc hZ hcg)
    _ ≤ _ := by
      dsimp [F]
      linarith only [mul_nonneg ha (Real.sqrt_nonneg V)]

/-- Integrate the dyadic block bound. Only the square-root term uses the
upper bound for log W; the remaining two terms retain both endpoints. -/
theorem integrate (x U V q T : ℝ) (f : ℝ → ℝ)
    (hx : 0 < x) (_hq : 0 < q) (hU40 : 40 ≤ U) (hV40 : 40 ≤ V)
    (hUV : U * V ≤ x / 4)
    (hsupp : ∀ W, W ∉ Set.Icc V (x / U) → f W = 0)
    (hint : IntegrableOn (fun W => f W / W) (Set.Ioi 0))
    (hT : T ≤ 4 * ∫ W in Set.Ioi (0:ℝ), f W / W)
    (hW : ∀ W ∈ Set.Icc V (x / U),
      f W ≤ (1.1/8) * (0.5 * Real.sqrt x * Real.sqrt W + 0.30 * (x / Real.sqrt q) +
        1.17 * (x / Real.sqrt (x / q))) * Real.log W) :
    T ≤ (0.0825 * (x / Real.sqrt q) + 0.32175 * (x / Real.sqrt (x / q))) *
      Real.log (x / (U * V)) * Real.log (V * x / U) +
      0.55 * (x / Real.sqrt U) * Real.log (x / U) := by
  have hU : 0 < U := by linarith
  have hV : 0 < V := by linarith
  have hZ : V ≤ x / U := (le_div_iff₀ hU).mpr (by nlinarith)
  have hlog : 0 ≤ Real.log (x / U) := Real.log_nonneg (by linarith)
  let a := 1.1/8 * Real.sqrt x * Real.log (x / U)
  let b := 1.1/16 * (0.30 * (x / Real.sqrt q) + 1.17 * (x / Real.sqrt (x / q)))
  have hb : ∀ W ∈ Set.Icc V (x / U),
      f W ≤ a / 2 * Real.sqrt W + 2 * b * Real.log W := by
    intro W h
    have hl := Real.log_le_log (hV.trans_le h.1) h.2
    have hp := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 1.1/8 * (0.5 * Real.sqrt x * Real.sqrt W))
    unfold a b
    linarith only [hW W h,hp]
  have he := integral_bound f hV hZ hsupp hint a b (by unfold a; positivity) hb
  have hroot : Real.sqrt x * Real.sqrt (x / U) = x / Real.sqrt U := by
    rw [Real.sqrt_div hx.le, ← mul_div_assoc, Real.mul_self_sqrt hx.le]
  have hminus : Real.log (x / (U * V)) = Real.log (x / U) - Real.log V := by
    rw [← div_div, Real.log_div (by positivity) hV.ne']
  have hplus : Real.log (V * x / U) = Real.log V + Real.log (x / U) := by
    rw [mul_div_assoc, Real.log_mul hV.ne' (by positivity)]
  refine hT.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  unfold a b
  rw [hminus,hplus, ← hroot]
  ring

end UnitIntegral

namespace UnitTrivial

open TaoFivePrimes

private lemma mass {x : ℝ} (hx : 1 ≤ x) (alpha : ℝ) :
    ‖smoothedExpSum eta0 2 x alpha‖ ≤ 3 * x := by
  have hnonneg (t : ℝ) : 0 ≤ eta0 t := by
    unfold eta0
    split
    · exact mul_nonneg (by norm_num) (le_max_left _ _)
    · exact le_rfl
  have hmax (t : ℝ) : |eta0 t| ≤ 2.8 := by
    rw [abs_of_nonneg (hnonneg t)]
    unfold eta0
    split
    · have h : max 0 (Real.log 2 - |Real.log (2*t)|) ≤ 0.7 :=
        max_le (by norm_num) (by linarith [Real.log_two_lt_d9, abs_nonneg (Real.log (2*t))])
      linarith
    · norm_num
  have hsupp (t : ℝ) (ht : 1 < t) : eta0 t = 0 := by
    have hl := (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith : 2 ≤ 2*t)).trans (le_abs_self _)
    rw [eta0, if_pos (by linarith : 0 < t), max_eq_left (sub_nonpos.mpr hl), mul_zero]
  calc
    _ ≤ ‖smoothedExpSum eta0 2 x 0‖ :=
      norm_smoothedExpSum_le_zero_freq eta0 2 x alpha hx hnonneg hsupp
    _ ≤ 2.8 * Chebyshev.psi x := smoothedExpSum_zero_le_sup_mul_psi eta0 _ 2 x hx hmax hsupp
    _ ≤ 3 * x := by linarith [rosser_schoenfeld_psi_le x (by linarith)]

private lemma log_big {z : ℝ} (hz : 3^9 ≤ z) : 9.7 ≤ Real.log z := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^9) hz
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_three_gt_d9]

private lemma leading {x q K : ℝ} (hx : 6400 ≤ x) (hq : 1600 ≤ q) (hL : x/q ≤ K) :
    720 * (x / K^2) ≤
      (96 / Real.pi ^ 2) * (x / (x / q) ^ 2) *
        Real.log (4 * x) * Real.log (4 * Real.exp 1 * q / Real.pi) := by
  have xp : 0 < x := by linarith
  have qp : 0 < q := by linarith
  have hp : 0 < x/q := by positivity
  have kp := hp.trans_le hL
  have hc : 9.5 ≤ 96 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have h1 := log_big (by linarith : 3^9 ≤ 4*x)
  have h2 : 7.9 ≤ Real.log (4 * Real.exp 1 * q / Real.pi) := by
    have hg : Real.exp 1 * 2^10 ≤ 4 * Real.exp 1 * q / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).mpr
      have he := Real.exp_pos 1
      nlinarith only [he,mul_le_mul_of_nonneg_left hq he.le,
        mul_le_mul_of_nonneg_left Real.pi_lt_four.le he.le]
    have ht := Real.log_le_log (by positivity) hg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at ht
    norm_num at ht
    linarith only [ht,Real.log_two_gt_d9]
  have h3 : x/K^2 ≤ x/(x/q)^2 := div_le_div_of_nonneg_left xp.le (by positivity)
    (pow_le_pow_left₀ hp.le hL 2)
  calc
    _ ≤ 9.5 * (x / K^2) * 9.7 * 7.9 := by linarith only [show 0 ≤ x / K^2 by positivity]
    _ ≤ _ := by gcongr

private lemma second {x q U V : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hp : 0 < U) (hv : 40 ≤ V) (huv : U * V ≤ q)
    (hl : 15 ≤ x/q) (hl' : x/q ≤ 25) :
    0.39 * (x / 5) * 2.5 * 9.7 ≤
      (0.1 * (x / Real.sqrt q) + 0.39 * (x / Real.sqrt (x / q))) *
        Real.log (x / (U * V)) * Real.log (V * x / U) := by
  have vp : 0 < V := by linarith
  have hr : 15 ≤ x / (U * V) :=
    hl.trans (div_le_div_of_nonneg_left hx.le (by positivity) huv)
  have h1 : 2.5 ≤ Real.log (x / (U * V)) := by
    have hpow : (2:ℝ)^11 ≤ (x / (U*V))^3 :=
      (by norm_num : (2:ℝ)^11 ≤ 15^3).trans (pow_le_pow_left₀ (by norm_num) hr 3)
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow,Real.log_pow] at hlog
    norm_num at hlog
    linarith only [hlog, Real.log_two_gt_d9]
  have h2 : 9.7 ≤ Real.log (V * x / U) := by
    apply log_big
    rw [show V*x/U = V^2 * (x/(U*V)) by field_simp]
    exact (by norm_num : (3:ℝ)^9 ≤ 40^2 * 15).trans (by gcongr)
  have hs : Real.sqrt (x/q) ≤ 5 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h0 : 0.39 * (x / 5) ≤ 0.1 * (x / Real.sqrt q) + 0.39 * (x / Real.sqrt (x / q)) := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    gcongr
  exact mul_le_mul (mul_le_mul h0 h1 (by norm_num) (by positivity))
    h2 (by norm_num) (mul_nonneg (by positivity) (by linarith))

/-- For x/q at most 25, the first two terms alone cover the total mass.
The second term is needed only above 15. -/
theorem small (x alpha U V : ℝ) (q : ℕ)
    (hU40 : 40 ≤ U) (hV40 : 40 ≤ V) (hUx : U < x) (_hVx : V < x)
    (hUV : U * V ≤ x / 4) (_hUV2 : x ≤ U * V ^ 2)
    (hUVq : U * V < (q : ℝ) - 1) (hL : x / (q:ℝ) ≤ 25) :
    ‖TaoFivePrimes.smoothedExpSum TaoFivePrimes.eta0 2 x alpha‖ ≤
      (96 / Real.pi ^ 2) * (x / (x / q) ^ 2) *
          Real.log (4 * x) * Real.log (4 * Real.exp 1 * q / Real.pi) +
        (0.1 * (x / Real.sqrt q) + 0.39 * (x / Real.sqrt (x / q))) *
          Real.log (x / (U * V)) * Real.log (V * x / U) +
        (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) *
          Real.log (x / U) := by
  have hu : 0 < U := by linarith
  have hv : 0 < V := by linarith
  have huv : 1600 ≤ U * V := by nlinarith
  have hx : 6400 ≤ x := by linarith
  have hq : 1600 ≤ (q:ℝ) := by linarith
  have xp : 0 < x := by linarith
  have qp : 0 < (q:ℝ) := by linarith
  have hxU := Real.log_nonneg ((one_le_div hu).mpr hUx.le)
  refine (mass (by linarith : 1 ≤ x) alpha).trans ?_
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rcases le_total (x / (q:ℝ)) 15 with hs | hs
  · have h1 := Real.log_nonneg (show 1 ≤ x/(U*V) from
      (one_le_div (by positivity)).mpr (by linarith))
    have h2 := Real.log_nonneg (show 1 ≤ V*x/U from
      (one_le_div hu).mpr (by nlinarith))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [leading hx hq hs,xp]
  · have hsecond := second xp qp hu hV40 (by linarith) hs hL
    linarith only [leading hx hq hL,hsecond,xp]

end UnitTrivial

open TaoFivePrimes

namespace UnitNumerator

-- Save enough in the scale integral to cover the truncated logarithms.
lemma absorb {x U V q : ℝ} (hx : 0 < x) (hu : 0 < U) (hv : 40 ≤ V) (hq : 0 < q)
    (hL : 25 ≤ x/q) (hr : x/q ≤ x/(U*V)) :
    2.1 * q * Real.log V + (0.0825 * (x / Real.sqrt q) + 0.32175 * (x / Real.sqrt (x / q))) *
        Real.log (x / (U * V)) * Real.log (V * x / U) + 0.55 * (x / Real.sqrt U) * Real.log (x / U) ≤
      (0.1 * (x / Real.sqrt q) + 0.39 * (x / Real.sqrt (x / q))) *
          Real.log (x / (U * V)) * Real.log (V * x / U) +
        (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) * Real.log (x / U) := by
  have hv' : 0 < V := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ V)
  have h₁ : 3.2 ≤ Real.log (x/(U*V)) := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 25) (hL.trans hr)
    rw [show (25:ℝ) = 5^2 by norm_num, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl,Real.log_five_gt_d9]
  have h₂ : 2 * Real.log V ≤ Real.log (V*x/U) := by
    rw [show V*x/U = V^2 * (x/(U*V)) by field_simp, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
    linarith
  have h₃ : 0 ≤ Real.log (x/U) := by
    rw [show x/U = V * (x/(U*V)) by field_simp,Real.log_mul hv'.ne' (by positivity)]
    linarith
  have h₄ : 5 * q ≤ x / Real.sqrt (x/q) := by
    have hs : 5 ≤ Real.sqrt (x/q) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    calc
      _ ≤ Real.sqrt (x/q) * q := by gcongr
      _ = _ := by
        rw [eq_div_iff (by positivity),mul_right_comm,Real.mul_self_sqrt (by positivity),div_mul_cancel₀ _ hq.ne']
  have hpay : 2.1 * q * Real.log V ≤ 0.06825 * (x/Real.sqrt (x/q)) *
      Real.log (x/(U*V)) * Real.log (V*x/U) := by
    calc
      _ ≤ 0.06825 * (5*q) * 3.2 * (2 * Real.log V) := by
        linarith only [mul_nonneg hq.le hlog]
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by norm_num)) h₁
          (by norm_num) (by positivity)) h₂ (by positivity) (by
            have : 0 ≤ Real.log (x/(U*V)) := by linarith
            positivity)
  have hq' : 0 ≤ x / Real.sqrt q * Real.log (x/(U*V)) * Real.log (V*x/U) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith only [hpay,hq',mul_nonneg (show 0 ≤ x / Real.sqrt V by positivity) h₃]

end UnitNumerator

theorem solution
    (x alpha beta U V : ℝ) (a : ℤ) (q : ℕ)
    (hq : 4 ≤ q) (haq : Nat.Coprime a.natAbs q) (haunit : a.natAbs = 1)
    (halpha : 4 * alpha = (a : ℝ) / q + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (hU40 : 40 ≤ U) (hV40 : 40 ≤ V) (hUx : U < x) (hVx : V < x)
    (hUV : U * V ≤ x / 4) (hUV2 : x ≤ U * V ^ 2)
    (hUVq : U * V < (q : ℝ) - 1) :
    ‖TaoFivePrimes.smoothedExpSum TaoFivePrimes.eta0 2 x alpha‖ ≤
      (96 / Real.pi ^ 2) * (x / (x / q) ^ 2) *
          Real.log (4 * x) * Real.log (4 * Real.exp 1 * q / Real.pi) +
        (0.1 * (x / Real.sqrt q) + 0.39 * (x / Real.sqrt (x / q))) *
          Real.log (x / (U * V)) * Real.log (V * x / U) +
        (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) *
          Real.log (x / U) := by
  rcases le_total (x/(q:ℝ)) 25 with hL | hL
  · exact UnitTrivial.small x alpha U V q hU40 hV40 hUx hVx hUV hUV2 hUVq hL
  have hx : 0 < x := by linarith
  have hu : 0 < U := by linarith
  have hv : 0 < V := by linarith
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq0 : 1600 ≤ q := by
    have h : (1600:ℝ) ≤ q := by nlinarith
    exact_mod_cast h
  have hr : x/q ≤ x/(U*V) :=
    div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
  have he : x/(U*V) ≤ V := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hi := UnitRow.first x alpha beta U V a q haunit halpha hbeta hU40 hV40 hUx hVx hUV
    hUV2 hUVq (by
      intro d hd
      obtain ⟨hd1,hdu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hd' := (Nat.le_floor_iff (show 0 ≤ U*V by positivity)).mp hdu
      exact UnitShort.short hd1 hV40 hq0 (hd'.trans_lt hUVq) (by linarith) haunit halpha hbeta)
  obtain ⟨hsupp,hint,ht⟩ :=
    theorem51_typeII_dyadic_representation x alpha U V hx hU40 hV40 hUx hVx hUV hUV2
  have hii := UnitIntegral.integrate x U V q (theorem51TypeII x alpha U V)
    (fun W => ‖UnitScale.raw x alpha U V W‖) hx hq' hU40 hV40 hUV hsupp hint ht (by
      intro W hW
      have hw := hV40.trans hW.1
      have hw' : 40 ≤ x/W := by
        apply hU40.trans
        rw [le_div_iff₀ (by linarith : 0 < W),mul_comm]
        exact (le_div_iff₀ hu).mp hW.2
      exact UnitScale.sharp x alpha beta U V W a q hq0 hw hw' ((hr.trans he).trans hW.1)
        haunit halpha hbeta)
  linarith only [hi,hii,UnitNumerator.absorb hx hu hV40 hq' hL hr]
