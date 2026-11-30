-- Prove2me | solution 1 for LowRandomnessDP.KNorm.theorem_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:19.975882+00:00
-- url     : https://prove2.me/submissions/0c3322cf-6f01-4273-b00d-846b0943c679

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace LRDP_KY

def F (x : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ n * x⌋₊
def G (x : ℝ) (n : ℕ) : ℝ := (F x n : ℝ) / 2 ^ n
def Dg (x : ℝ) (n : ℕ) : Prop := Odd (F x n)

instance (x : ℝ) (n : ℕ) : Decidable (Dg x n) := by unfold Dg; infer_instance

lemma F_succ_div (x : ℝ) (n : ℕ) : F x (n + 1) / 2 = F x n := by
  unfold F
  rw [← Nat.floor_div_ofNat]
  congr 1
  ring

lemma G_nonneg (x : ℝ) (n : ℕ) : 0 ≤ G x n := by unfold G; positivity

lemma G_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : G x n ≤ x := by
  unfold G F
  rw [div_le_iff₀ (by positivity)]
  have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * x by positivity)
  linarith

lemma G_gt (x : ℝ) (n : ℕ) : x - (1 / 2 : ℝ) ^ n < G x n := by
  unfold G F
  have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [lt_div_iff₀ h2, sub_mul, div_pow, one_pow, div_mul_cancel₀ _ (ne_of_gt h2)]
  linarith

lemma G_tendsto {x : ℝ} (hx : 0 ≤ x) : Tendsto (G x) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => x - (1 / 2 : ℝ) ^ n) atTop (𝓝 x) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_sub x
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => le_of_lt (G_gt x n)) (fun n => G_le hx n)

lemma digit_eq (x : ℝ) (n : ℕ) :
    (if Dg x (n + 1) then (1 / 2 : ℝ) ^ (n + 1) else 0) = G x (n + 1) - G x n := by
  have hdm := Nat.div_add_mod (F x (n + 1)) 2
  rw [F_succ_div] at hdm
  have hm := Nat.mod_two_eq_zero_or_one (F x (n + 1))
  unfold G
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rcases hm with hm | hm
  · have hodd : ¬ Dg x (n + 1) := by unfold Dg; rw [Nat.odd_iff]; omega
    rw [if_neg hodd]
    have : (F x (n + 1) : ℝ) = 2 * F x n := by
      have : F x (n + 1) = 2 * F x n := by omega
      exact_mod_cast this
    rw [this, pow_succ]
    field_simp
    ring
  · have hodd : Dg x (n + 1) := by unfold Dg; rw [Nat.odd_iff]; omega
    rw [if_pos hodd]
    have : (F x (n + 1) : ℝ) = 2 * F x n + 1 := by
      have : F x (n + 1) = 2 * F x n + 1 := by omega
      exact_mod_cast this
    rw [this, one_div_pow, pow_succ]
    field_simp
    ring

lemma tail_hasSum {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    HasSum (fun n => if N < n ∧ Dg x n then (1 / 2 : ℝ) ^ n else 0) (x - G x N) := by
  set f : ℕ → ℝ := fun n => if N < n ∧ Dg x n then (1 / 2 : ℝ) ^ n else 0 with hf
  have hnn : ∀ n, 0 ≤ f n := by intro n; simp only [hf]; split_ifs <;> positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hS : ∀ k, ∑ n ∈ Finset.range (k + (N + 1)), f n = G x (k + N) - G x N := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, sub_self]
      apply Finset.sum_eq_zero
      intro n hn
      have : ¬ N < n := by simp at hn; omega
      simp [hf, this]
    | succ k ih =>
      rw [show k + 1 + (N + 1) = (k + (N + 1)) + 1 by ring, Finset.sum_range_succ, ih]
      have hfk : f (k + (N + 1)) = G x (k + N + 1) - G x (k + N) := by
        rw [← digit_eq]
        simp only [hf]
        have : N < k + (N + 1) := by omega
        rw [show k + N + 1 = k + (N + 1) by ring]
        by_cases hD : Dg x (k + (N + 1)) <;> simp [this, hD]
      rw [hfk, show k + 1 + N = k + N + 1 by ring]
      ring
  rw [← tendsto_add_atTop_iff_nat (N + 1)]
  simp_rw [hS]
  exact ((G_tendsto hx).comp (tendsto_add_atTop_nat N)).sub_const _

lemma ofReal_half_pow (n : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma tail_ennreal {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑' n, (if N < n ∧ Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0) = ENNReal.ofReal (x - G x N) := by
  have h := tail_hasSum hx N
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity)
    h.summable]
  congr 1
  funext n
  split_ifs
  · exact (ofReal_half_pow n).symm
  · simp

lemma total_ennreal {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑' n, (if Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0) = ENNReal.ofReal x := by
  have h1 : ∑' n, (if Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0) =
      (if Dg x 0 then (2⁻¹ : ℝ≥0∞) ^ 0 else 0) +
      ∑' n, (if n = 0 then 0 else (if Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0)) := by
    convert ENNReal.tsum_eq_add_tsum_ite 0
  have h2 : ∑' n, (if n = 0 then 0 else (if Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0)) =
      ∑' n, (if 0 < n ∧ Dg x n then (2⁻¹ : ℝ≥0∞) ^ n else 0) := by
    congr 1
    funext n
    by_cases hn : n = 0
    · simp [hn]
    · have : 0 < n := Nat.pos_of_ne_zero hn
      simp [hn, this]
  rw [h1, h2, tail_ennreal hx0 0]
  have hG0 : G x 0 = (⌊x⌋₊ : ℝ) := by simp [G, F]
  rcases lt_or_eq_of_le hx1 with hlt | heq
  · have hF : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hlt
    have hD : ¬ Dg x 0 := by simp [Dg, F, hF]
    simp [hD, hG0, hF]
  · subst heq
    have hD : Dg 1 0 := by simp [Dg, F]
    simp [hD, hG0]

lemma tail_le {x : ℝ} (N : ℕ) (J : ℕ) :
    x - G x N ≤ (if N ≤ J then x else (1 / 2 : ℝ) ^ N) := by
  split_ifs with h
  · linarith [G_nonneg x N]
  · linarith [G_gt x N]

lemma key_ineq (t : ℝ) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    t * Real.log t ≤ (t - 1) * Real.log 2 := by
  have hc := Real.convexOn_mul_log.2 (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show 0 ≤ 2 * (1 - t) by linarith)
    (show 0 ≤ 2 * t - 1 by linarith) (show 2 * (1 - t) + (2 * t - 1) = 1 by ring)
  simp only [smul_eq_mul] at hc
  have e1 : 2 * (1 - t) * (1 / 2) + (2 * t - 1) * 1 = t := by ring
  rw [e1] at hc
  have e2 : Real.log (1 / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [e2, Real.log_one] at hc
  nlinarith [hc]

def nu (x : ℝ) : ℝ≥0∞ := ∑' N : ℕ, ENNReal.ofReal (x - G x N)

lemma nu_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nu x ≤ ENNReal.ofReal (Real.negMulLog x / Real.log 2) + 2 * ENNReal.ofReal x := by
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · subst h0
    have : nu 0 = 0 := by simp [nu, G, F]
    rw [this]; exact bot_le
  have hex : ∃ J : ℕ, (1 / 2 : ℝ) ^ (J + 1) < x := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num))
    obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds hpos)).exists
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
  classical
  set J := Nat.find hex with hJdef
  have hJ1 : (1 / 2 : ℝ) ^ (J + 1) < x := Nat.find_spec hex
  have hJ2 : x ≤ (1 / 2 : ℝ) ^ J := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · rw [hJ0]; simpa using hx1
    · have := Nat.find_min hex (show J - 1 < J by omega)
      rw [show J - 1 + 1 = J by omega] at this
      exact not_lt.1 this
  set h : ℕ → ℝ := fun N => if N ≤ J then x else (1 / 2 : ℝ) ^ N with hh
  have hsum_tail : Summable (fun i => h (i + (J + 1))) := by
    have : (fun i => h (i + (J + 1))) = fun i => (1 / 2 : ℝ) ^ (J + 1) * (1 / 2 : ℝ) ^ i := by
      funext i
      simp only [hh]
      rw [if_neg (by omega), pow_add, mul_comm]
    rw [this]
    exact (summable_geometric_two).mul_left _
  have hsum : Summable h := (summable_nat_add_iff (J + 1)).1 hsum_tail
  have hval : ∑' N, h N = (J + 1) * x + (1 / 2 : ℝ) ^ J := by
    rw [← hsum.sum_add_tsum_nat_add (J + 1)]
    have e1 : ∑ i ∈ Finset.range (J + 1), h i = (J + 1) * x := by
      rw [Finset.sum_congr rfl (fun i hi => by
        simp only [hh]; rw [if_pos (by simp at hi; omega)])]
      simp
    have e2 : ∑' i, h (i + (J + 1)) = (1 / 2 : ℝ) ^ J := by
      have : (fun i => h (i + (J + 1))) = fun i => (1 / 2 : ℝ) ^ (J + 1) * (1 / 2 : ℝ) ^ i := by
        funext i
        simp only [hh]
        rw [if_neg (by omega), pow_add, mul_comm]
      rw [this, tsum_mul_left, tsum_geometric_two, pow_succ]
      ring
    rw [e1, e2]
  have hle : nu x ≤ ENNReal.ofReal ((J + 1) * x + (1 / 2 : ℝ) ^ J) := by
    rw [← hval, ENNReal.ofReal_tsum_of_nonneg (fun N => by simp only [hh]; split_ifs <;> positivity)
      hsum]
    exact ENNReal.tsum_le_tsum (fun N => ENNReal.ofReal_le_ofReal (tail_le N J))
  refine le_trans hle ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set q : ℝ := (1 / 2 : ℝ) ^ J with hq
  have hqpos : 0 < q := by positivity
  set t : ℝ := x / q with ht
  have hxt : x = t * q := by rw [ht]; field_simp
  have ht1 : 1 / 2 ≤ t := by
    rw [ht, le_div_iff₀ hqpos]
    have : (1 / 2 : ℝ) ^ (J + 1) = q * (1 / 2) := by rw [hq, pow_succ]
    linarith
  have ht2 : t ≤ 1 := by rw [ht, div_le_one hqpos]; exact hJ2
  have htpos : 0 < t := by linarith
  have hlogq : Real.log q = - (J * Real.log 2) := by
    rw [hq, Real.log_pow, one_div, Real.log_inv]; ring
  have hlogx : Real.log x = Real.log t - J * Real.log 2 := by
    rw [hxt, Real.log_mul (ne_of_gt htpos) (ne_of_gt hqpos), hlogq]; ring
  have hkey := key_ineq t ht1 ht2
  have hA : t * Real.log t / Real.log 2 ≤ t - 1 := by
    rw [div_le_iff₀ hlog2]; linarith
  have hreal : (J + 1) * x + q ≤ Real.negMulLog x / Real.log 2 + 2 * x := by
    rw [Real.negMulLog, hlogx]
    have e : -x * (Real.log t - J * Real.log 2) / Real.log 2 =
        J * x - q * (t * Real.log t / Real.log 2) := by
      rw [hxt]; field_simp; ring
    rw [e, hxt]
    nlinarith [mul_le_mul_of_nonneg_left hA (le_of_lt hqpos)]
  calc ENNReal.ofReal ((J + 1) * x + q)
      ≤ ENNReal.ofReal (Real.negMulLog x / Real.log 2 + 2 * x) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Real.negMulLog x / Real.log 2) + 2 * ENNReal.ofReal x := by
      rw [ENNReal.ofReal_add (div_nonneg (Real.negMulLog_nonneg hx0 hx1) (le_of_lt hlog2))
        (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp


open LowRandomnessDP.KNorm
open Classical

def tailV {ι : Type} (V : DDG ι) (i : ι) (N : ℕ) : ℝ≥0∞ :=
  ∑' w : V.leaves, if V.label w = i ∧ N < w.val.length then wordMass w.val else 0

lemma natCast_eq_tsum (n : ℕ) : (n : ℝ≥0∞) = ∑' N : ℕ, if N < n then 1 else 0 := by
  rw [tsum_eq_sum (s := Finset.range n) (fun b hb => by
    simp only [Finset.mem_range] at hb; simp [hb])]
  rw [Finset.sum_congr rfl (fun N hN => if_pos (Finset.mem_range.1 hN))]
  simp

lemma expectedBits_eq {ι : Type} (V : DDG ι) :
    V.expectedBits = ∑' i, ∑' N, tailV V i N := by
  classical
  unfold DDG.expectedBits tailV
  have h : ∀ w : V.leaves, wordMass w.val * (w.val.length : ℝ≥0∞) =
      ∑' i, ∑' N : ℕ, (if V.label w = i ∧ N < w.val.length then wordMass w.val else 0) := by
    intro w
    rw [tsum_eq_single (V.label w) (fun i hi => by
      simp [Ne.symm hi])]
    rw [natCast_eq_tsum, ← ENNReal.tsum_mul_left]
    congr 1
    funext N
    by_cases hN : N < w.val.length <;> simp [hN]
  rw [tsum_congr h, ENNReal.tsum_comm]
  congr 1
  funext i
  rw [ENNReal.tsum_comm]

lemma law_apply {ι : Type} (V : DDG ι) (i : ι) :
    V.law i = ∑' w : V.leaves, if V.label w = i then wordMass w.val else 0 := by
  classical
  simp only [DDG.law, PMF.map_apply]
  congr 1
  funext w
  by_cases h : V.label w = i
  · simp only [h, if_true]
    rfl
  · rw [if_neg (Ne.symm h), if_neg h]

lemma pow_inv_split {l n : ℕ} (h : l ≤ n) :
    (2⁻¹ : ℝ≥0∞) ^ l = ((2 ^ (n - l) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ≥0∞) ^ l = 2⁻¹ ^ l * ((2 : ℝ≥0∞) * 2⁻¹) ^ (n - l) := by rw [h2, one_pow, mul_one]
    _ = (2 : ℝ≥0∞) ^ (n - l) * (2⁻¹ ^ l * 2⁻¹ ^ (n - l)) := by rw [mul_pow]; ring
    _ = ((2 ^ (n - l) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [← pow_add, show l + (n - l) = n by omega]; push_cast; rfl

lemma U_tail_ge {ι : Type} (U : DDG ι) (p : PMF ι) (hU : U.law = p) (i : ι) (N : ℕ) :
    ENNReal.ofReal ((p i).toReal - G (p i).toReal N) ≤ tailV U i N := by
  classical
  set x := (p i).toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hpi : p i = ENNReal.ofReal x := (ENNReal.ofReal_toReal (PMF.apply_ne_top p i)).symm
  set A : ℝ≥0∞ := ∑' w : U.leaves,
    if U.label w = i ∧ w.val.length ≤ N then wordMass w.val else 0 with hAdef
  have hsplit : p i = A + tailV U i N := by
    rw [← hU, law_apply, hAdef, tailV, ← ENNReal.tsum_add]
    congr 1
    funext w
    by_cases h1 : U.label w = i
    · by_cases h2 : w.val.length ≤ N
      · have : ¬ N < w.val.length := by omega
        simp [h1, h2, this]
      · have : N < w.val.length := by omega
        simp [h1, h2, this]
    · simp [h1]
  have hfin : {w : U.leaves | w.val.length ≤ N}.Finite :=
    (List.finite_length_le Bool N).preimage Subtype.val_injective.injOn
  set s := hfin.toFinset with hs
  have hAs : A = ∑ w ∈ s, if U.label w = i then (2⁻¹ : ℝ≥0∞) ^ w.val.length else 0 := by
    rw [hAdef, tsum_eq_sum (s := s) (fun w hw => by
      have : ¬ w.val.length ≤ N := by simpa [hs] using hw
      simp [this])]
    apply Finset.sum_congr rfl
    intro w hw
    have : w.val.length ≤ N := by simpa [hs] using hw
    simp [this, wordMass]
  set M : ℕ := ∑ w ∈ s, if U.label w = i then 2 ^ (N - w.val.length) else 0 with hM
  have hAM : A = (M : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N := by
    rw [hAs, hM, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    have hl : w.val.length ≤ N := by simpa [hs] using hw
    by_cases h : U.label w = i
    · simp only [h, if_true]
      exact pow_inv_split hl
    · simp [h]
  have hAofReal : A = ENNReal.ofReal ((M : ℝ) / 2 ^ N) := by
    rw [hAM, show (M : ℝ) / 2 ^ N = (M : ℝ) * (1 / 2) ^ N by rw [one_div_pow]; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_half_pow]
  have hAle : A ≤ p i := by rw [hsplit]; exact le_self_add
  have hMle : (M : ℝ) / 2 ^ N ≤ x := by
    rw [hAofReal, hpi] at hAle
    exact (ENNReal.ofReal_le_ofReal_iff hx0).1 hAle
  have hMF : M ≤ F x N := by
    apply Nat.le_floor
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    rw [div_le_iff₀ h2] at hMle
    linarith
  have hAG : A ≤ ENNReal.ofReal (G x N) := by
    rw [hAofReal]
    apply ENNReal.ofReal_le_ofReal
    unfold G
    gcongr
  have hAtop : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAG
  calc ENNReal.ofReal (x - G x N) = ENNReal.ofReal x - ENNReal.ofReal (G x N) :=
        ENNReal.ofReal_sub _ (G_nonneg x N)
    _ ≤ ENNReal.ofReal x - A := tsub_le_tsub_left hAG _
    _ = tailV U i N := by rw [← hpi, hsplit, ENNReal.add_sub_cancel_left hAtop]


lemma x_bounds {ι : Type} (p : PMF ι) (i : ι) : 0 ≤ (p i).toReal ∧ (p i).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one i)⟩

def enc (ι : Type) [Countable ι] : ι → ℕ := Classical.choose (Countable.exists_injective_nat ι)

lemma enc_inj (ι : Type) [Countable ι] : Function.Injective (enc ι) :=
  Classical.choose_spec (Countable.exists_injective_nat ι)

section Constr

variable {ι : Type} [Countable ι] (p : PMF ι)

def Al : Type := {c : ℕ × ι // Dg (p c.2).toReal c.1}

def ltA (a b : Al p) : Prop := a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ enc ι a.1.2 < enc ι b.1.2)

lemma Al_ge (a : Al p) : (2⁻¹ : ℝ≥0∞) ^ a.1.1 ≤ p a.1.2 := by
  have hD := a.2
  unfold Dg at hD
  have h1 : 1 ≤ F (p a.1.2).toReal a.1.1 := hD.pos
  have hx0 := (x_bounds p a.1.2).1
  have h2 : (F (p a.1.2).toReal a.1.1 : ℝ) ≤ 2 ^ a.1.1 * (p a.1.2).toReal :=
    Nat.floor_le (by positivity)
  have h3 : (1 : ℝ) ≤ 2 ^ a.1.1 * (p a.1.2).toReal := le_trans (by exact_mod_cast h1) h2
  have h4 : (1 / 2 : ℝ) ^ a.1.1 ≤ (p a.1.2).toReal := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]; linarith
  rw [← ofReal_half_pow, ← ENNReal.ofReal_toReal (PMF.apply_ne_top p a.1.2)]
  exact ENNReal.ofReal_le_ofReal h4

lemma ltA_le {a b : Al p} (h : ltA p b a) : b.1.1 ≤ a.1.1 := by
  rcases h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

lemma ltA_irrefl (a : Al p) : ¬ ltA p a a := by
  rintro (h | h)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

lemma ltA_trans {a b c : Al p} (h1 : ltA p a b) (h2 : ltA p b c) : ltA p a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2.1 ▸ h1)
  · exact Or.inl (h1.1 ▸ h2)
  · exact Or.inr ⟨h1.1.trans h2.1, lt_trans h1.2 h2.2⟩

lemma ltA_total {a b : Al p} (h : a ≠ b) : ltA p a b ∨ ltA p b a := by
  rcases lt_trichotomy a.1.1 b.1.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy (enc ι a.1.2) (enc ι b.1.2) with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exfalso
      apply h
      apply Subtype.ext
      exact Prod.ext h1 (enc_inj ι h2)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

lemma pre_finite (a : Al p) : {b : Al p | ltA p b a}.Finite := by
  set n := a.1.1
  have hS : {i : ι | (2⁻¹ : ℝ≥0∞) ^ n ≤ p i}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (by rw [p.tsum_coe]; simp)
      (pow_ne_zero _ (by simp))
  have hfin : (Subtype.val ⁻¹' (Set.Iic n ×ˢ {i : ι | (2⁻¹ : ℝ≥0∞) ^ n ≤ p i}) :
      Set (Al p)).Finite :=
    ((Set.finite_Iic n).prod hS).preimage Subtype.val_injective.injOn
  refine hfin.subset ?_
  intro b hb
  have hle : b.1.1 ≤ n := ltA_le p hb
  refine ⟨hle, ?_⟩
  show (2⁻¹ : ℝ≥0∞) ^ n ≤ p b.1.2
  refine le_trans ?_ (Al_ge p b)
  exact pow_le_pow_of_le_one (by simp) (by norm_num) hle

def Pre (a : Al p) : Finset (Al p) := (pre_finite p a).toFinset

lemma mem_Pre {a b : Al p} : b ∈ Pre p a ↔ ltA p b a := by
  simp [Pre]

def off (a : Al p) : ℕ := ∑ b ∈ Pre p a, 2 ^ (a.1.1 - b.1.1)

lemma off_mono {a a' : Al p} (h : ltA p a a') :
    2 ^ (a'.1.1 - a.1.1) * (off p a + 1) ≤ off p a' := by
  have hsub : insert a (Pre p a) ⊆ Pre p a' := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (mem_Pre p).2 h
    · exact (mem_Pre p).2 (ltA_trans p ((mem_Pre p).1 hb) h)
  have hnot : a ∉ Pre p a := fun h' => ltA_irrefl p a ((mem_Pre p).1 h')
  have hle : a.1.1 ≤ a'.1.1 := ltA_le p h
  calc 2 ^ (a'.1.1 - a.1.1) * (off p a + 1)
      = ∑ b ∈ insert a (Pre p a), 2 ^ (a'.1.1 - b.1.1) := by
        rw [Finset.sum_insert hnot, off, mul_add, mul_one, Finset.mul_sum, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        have hb' : b.1.1 ≤ a.1.1 := ltA_le p ((mem_Pre p).1 hb)
        rw [← pow_add]
        congr 1
        omega
    _ ≤ ∑ b ∈ Pre p a', 2 ^ (a'.1.1 - b.1.1) := Finset.sum_le_sum_of_subset hsub
    _ = off p a' := rfl

lemma sum_Al (g : ℕ → ι → ℝ≥0∞) :
    ∑' a : Al p, g a.1.1 a.1.2 = ∑' i, ∑' n, if Dg (p i).toReal n then g n i else 0 := by
  have h := tsum_subtype {c : ℕ × ι | Dg (p c.2).toReal c.1} (fun c => g c.1 c.2)
  refine h.trans ?_
  have hc : ∀ c : ℕ × ι, {c : ℕ × ι | Dg (p c.2).toReal c.1}.indicator (fun c => g c.1 c.2) c =
      (fun (a : ℕ) (b : ι) => if Dg (p b).toReal a then g a b else 0) c.1 c.2 := by
    intro c; simp [Set.indicator_apply]
  rw [tsum_congr hc]
  exact (ENNReal.tsum_prod (f := fun (a : ℕ) (b : ι) =>
    if Dg (p b).toReal a then g a b else 0)).trans ENNReal.tsum_comm

lemma digits_total (i : ι) :
    ∑' n, (if Dg (p i).toReal n then (2⁻¹ : ℝ≥0∞) ^ n else 0) = p i := by
  rw [total_ennreal (x_bounds p i).1 (x_bounds p i).2, ENNReal.ofReal_toReal (PMF.apply_ne_top p i)]

lemma mass_one : ∑' a : Al p, (2⁻¹ : ℝ≥0∞) ^ a.1.1 = 1 := by
  rw [sum_Al p (fun n _ => (2⁻¹ : ℝ≥0∞) ^ n)]
  simp_rw [digits_total p]
  exact p.tsum_coe

lemma off_lt (a : Al p) : off p a < 2 ^ a.1.1 := by
  set n := a.1.1
  have hnot : a ∉ Pre p a := fun h' => ltA_irrefl p a ((mem_Pre p).1 h')
  have h1 : ∑ b ∈ insert a (Pre p a), (2⁻¹ : ℝ≥0∞) ^ b.1.1 ≤ 1 :=
    (ENNReal.sum_le_tsum (f := fun b : Al p => (2⁻¹ : ℝ≥0∞) ^ b.1.1) _).trans_eq (mass_one p)
  have h2 : ∑ b ∈ insert a (Pre p a), (2⁻¹ : ℝ≥0∞) ^ b.1.1 =
      ((off p a + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [Finset.sum_insert hnot, off]
    push_cast
    rw [add_mul, one_mul, add_comm, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b.1.1 ≤ n := ltA_le p ((mem_Pre p).1 hb)
    rw [pow_inv_split hb']
    push_cast
    rfl
  rw [h2] at h1
  have h3 : ((off p a + 1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by
    have hc : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    calc ((off p a + 1 : ℕ) : ℝ≥0∞) = ((off p a + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ ^ n * 2 ^ n) := by
          rw [hc, mul_one]
      _ = (((off p a + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n) * 2 ^ n := by ring
      _ ≤ 1 * 2 ^ n := by gcongr
      _ = 2 ^ n := one_mul _
  have h4 : off p a + 1 ≤ 2 ^ n := by exact_mod_cast h3
  omega

end Constr

def val (w : List Bool) : ℕ := w.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

lemma foldl_val (t : List Bool) (c : ℕ) :
    t.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) c = c * 2 ^ t.length + val t := by
  induction t generalizing c with
  | nil => simp [val]
  | cons b t ih =>
    have hv : val (b :: t) = (2 * 0 + (if b then 1 else 0)) * 2 ^ t.length + val t := by
      simp only [val, List.foldl_cons]
      exact ih _
    rw [List.foldl_cons, ih, hv, List.length_cons]
    ring

lemma val_append (u t : List Bool) : val (u ++ t) = val u * 2 ^ t.length + val t := by
  rw [val, List.foldl_append, foldl_val]
  rfl

lemma val_lt (t : List Bool) : val t < 2 ^ t.length := by
  induction t with
  | nil => simp [val]
  | cons b t ih =>
    have : val (b :: t) = (2 * 0 + (if b then 1 else 0)) * 2 ^ t.length + val t := by
      rw [val, List.foldl_cons, foldl_val]
    rw [this, List.length_cons, pow_succ]
    have hb : (if b then 1 else 0) ≤ 1 := by split_ifs <;> omega
    nlinarith

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => bits n (v / 2) ++ [decide (v % 2 = 1)]

lemma bits_length (n v : ℕ) : (bits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [bits, ih]

lemma val_bits (n v : ℕ) (h : v < 2 ^ n) : val (bits n v) = v := by
  induction n generalizing v with
  | zero =>
    simp at h
    subst h
    rfl
  | succ n ih =>
    rw [bits, val_append, ih (v / 2) (by rw [pow_succ] at h; omega)]
    have : val [decide (v % 2 = 1)] = if v % 2 = 1 then 1 else 0 := by
      simp [val]
    rw [this]
    simp only [List.length_singleton, pow_one]
    split_ifs with hv <;> omega

section Tree

variable {ι : Type} [Countable ι] (p : PMF ι)

def phi (a : Al p) : List Bool := bits a.1.1 (off p a)

lemma phi_len (a : Al p) : (phi p a).length = a.1.1 := bits_length _ _

lemma phi_val (a : Al p) : val (phi p a) = off p a := val_bits _ _ (off_lt p a)

lemma phi_inj : Function.Injective (phi p) := by
  intro a b hab
  by_contra hne
  have hl : a.1.1 = b.1.1 := by rw [← phi_len p a, hab, phi_len]
  have hv : off p a = off p b := by rw [← phi_val p a, hab, phi_val]
  rcases ltA_total p hne with h | h
  · have := off_mono p h
    rw [hl, Nat.sub_self, pow_zero, one_mul] at this
    omega
  · have := off_mono p h
    rw [hl, Nat.sub_self, pow_zero, one_mul] at this
    omega

def T : DDG ι where
  leaves := Set.range (phi p)
  label w := ((Equiv.ofInjective (phi p) (phi_inj p)).symm w).1.2
  prefix_free := by
    rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ ⟨t, ht⟩
    by_cases h0 : t = []
    · subst h0
      simpa using ht
    · exfalso
      have hlen : (phi p b).length = (phi p a).length + t.length := by
        rw [← ht, List.length_append]
      rw [phi_len, phi_len] at hlen
      have htpos : 0 < t.length := List.length_pos_iff.2 h0
      have hlt : ltA p a b := Or.inl (by omega)
      have hm := off_mono p hlt
      have hvb : off p b = off p a * 2 ^ t.length + val t := by
        rw [← phi_val p b, ← ht, val_append, phi_val]
      have hvt := val_lt t
      rw [show b.1.1 - a.1.1 = t.length by omega] at hm
      rw [hvb] at hm
      generalize 2 ^ t.length = P at hm hvt
      have : P * (off p a + 1) = off p a * P + P := by ring
      generalize off p a * P = X at hm this
      omega
  terminates := by
    rw [ENNReal.summable.hasSum_iff]
    rw [← (Equiv.ofInjective (phi p) (phi_inj p)).tsum_eq]
    simp only [Equiv.ofInjective_apply, wordMass, phi_len]
    exact mass_one p

def eT : Al p ≃ (T p).leaves := Equiv.ofInjective (phi p) (phi_inj p)

lemma eT_val (a : Al p) : ((eT p a) : List Bool) = phi p a := rfl

lemma label_eT (a : Al p) : (T p).label (eT p a) = a.1.2 := by
  show ((Equiv.ofInjective (phi p) (phi_inj p)).symm
    (Equiv.ofInjective (phi p) (phi_inj p) a)).1.2 = a.1.2
  rw [Equiv.symm_apply_apply]

lemma sumT (g : List Bool → ι → ℝ≥0∞) :
    ∑' w : (T p).leaves, g w.val ((T p).label w) = ∑' a : Al p, g (phi p a) a.1.2 := by
  rw [← (eT p).tsum_eq]
  congr 1
  funext a
  rw [label_eT, eT_val]

lemma T_law (i : ι) : (T p).law i = p i := by
  rw [law_apply]
  have h := sumT p (fun w j => if j = i then wordMass w else 0)
  rw [h]
  have h2 := sum_Al p (fun n j => if j = i then (2⁻¹ : ℝ≥0∞) ^ n else 0)
  rw [show (∑' a : Al p, if a.1.2 = i then wordMass (phi p a) else 0) =
      ∑' a : Al p, if a.1.2 = i then (2⁻¹ : ℝ≥0∞) ^ a.1.1 else 0 by
    congr 1; funext a; simp [wordMass, phi_len], h2]
  rw [tsum_eq_single i (fun j hj => by simp [hj])]
  simp only [if_true]
  exact digits_total p i

lemma T_tail (i : ι) (N : ℕ) :
    tailV (T p) i N = ENNReal.ofReal ((p i).toReal - G (p i).toReal N) := by
  unfold tailV
  have h := sumT p (fun w j => if j = i ∧ N < w.length then wordMass w else 0)
  rw [h]
  have h2 := sum_Al p (fun n j => if j = i ∧ N < n then (2⁻¹ : ℝ≥0∞) ^ n else 0)
  rw [show (∑' a : Al p, if a.1.2 = i ∧ N < (phi p a).length then wordMass (phi p a) else 0) =
      ∑' a : Al p, if a.1.2 = i ∧ N < a.1.1 then (2⁻¹ : ℝ≥0∞) ^ a.1.1 else 0 by
    congr 1; funext a; simp [wordMass, phi_len], h2]
  rw [tsum_eq_single i (fun j hj => by simp [hj])]
  rw [← tail_ennreal (x_bounds p i).1 N]
  congr 1
  funext n
  by_cases h1 : Dg (p i).toReal n <;> by_cases h2 : N < n <;> simp [h1, h2]

end Tree

end LRDP_KY

open LowRandomnessDP.KNorm

theorem solution {ι : Type} [Countable ι] (p : PMF ι) :
    ∃ T : DDG ι, T.law = p ∧ T.expectedBits ≤ entropyBits p + 2 ∧
      ∀ U : DDG ι, U.law = p → T.expectedBits ≤ U.expectedBits := by
  refine ⟨LRDP_KY.T p, ?_, ?_, ?_⟩
  · ext i
    exact LRDP_KY.T_law p i
  · rw [LRDP_KY.expectedBits_eq]
    simp_rw [LRDP_KY.T_tail]
    calc ∑' i, ∑' N, ENNReal.ofReal ((p i).toReal - LRDP_KY.G (p i).toReal N)
        = ∑' i, LRDP_KY.nu (p i).toReal := rfl
      _ ≤ ∑' i, (ENNReal.ofReal (Real.negMulLog (p i).toReal / Real.log 2) +
            2 * ENNReal.ofReal (p i).toReal) :=
          ENNReal.tsum_le_tsum (fun i => LRDP_KY.nu_le (LRDP_KY.x_bounds p i).1
            (LRDP_KY.x_bounds p i).2)
      _ = entropyBits p + 2 := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
          simp_rw [ENNReal.ofReal_toReal (PMF.apply_ne_top p _)]
          rw [p.tsum_coe, mul_one]
          rfl
  · intro U hU
    rw [LRDP_KY.expectedBits_eq, LRDP_KY.expectedBits_eq]
    exact ENNReal.tsum_le_tsum (fun i => ENNReal.tsum_le_tsum (fun N => by
      rw [LRDP_KY.T_tail]
      exact LRDP_KY.U_tail_ge U p hU i N))
