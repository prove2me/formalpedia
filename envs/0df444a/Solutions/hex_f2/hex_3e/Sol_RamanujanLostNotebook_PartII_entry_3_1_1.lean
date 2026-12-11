-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_1_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T17:33:56.483159+00:00
-- url     : https://prove2.me/submissions/4997a95c-ca6f-4d1e-93da-1f69e7dc625c

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

set_option autoImplicit false

open RamanujanLostNotebook.PartII

section Entry311Helpers

/-! ### Step 1: Triangular exponents, signed monomials, and theta summability -/

private def triPlus (k : ℤ) : ℕ := (k * (k + 1) / 2).toNat
private def triMinus (k : ℤ) : ℕ := (k * (k - 1) / 2).toNat

private lemma mul_add_one_nonneg_int (k : ℤ) : 0 ≤ k * (k + 1) := by
  by_cases hk : 0 ≤ k
  · exact mul_nonneg hk (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma two_mul_triPlus (k : ℤ) : (2 : ℤ) * (triPlus k : ℤ) = k * (k + 1) := by
  have hnn : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg (mul_add_one_nonneg_int k) (by norm_num)
  have hto : (triPlus k : ℤ) = k * (k + 1) / 2 := Int.toNat_of_nonneg hnn
  rw [hto]
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h : 2 * c * (2 * c + 1) = (c * (2 * c + 1)) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
    ring
  · have h : (2 * c + 1) * (2 * c + 1 + 1) = ((2 * c + 1) * (c + 1)) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
    ring

private lemma two_mul_triMinus (k : ℤ) : (2 : ℤ) * (triMinus k : ℤ) = k * (k - 1) := by
  have hrel : triMinus k = triPlus (-k) := by
    dsimp [triMinus, triPlus]
    have : k * (k - 1) = (-k) * (-k + 1) := by ring
    rw [this]
  rw [hrel, two_mul_triPlus]
  ring

private lemma tri_sum_cast (k : ℤ) : ((triPlus k + triMinus k : ℕ) : ℤ) = k ^ 2 := by
  have h1 := two_mul_triPlus k
  have h2 := two_mul_triMinus k
  push_cast
  linarith

private lemma neg_one_pow_tri_sum (k : ℤ) :
    (-1 : ℂ) ^ (triPlus k + triMinus k) = if k % 2 = 0 then 1 else -1 := by
  set S : ℕ := triPlus k + triMinus k
  have hS : (S : ℤ) = k ^ 2 := tri_sum_cast k
  set c : ℤ := k / 2
  by_cases he : k % 2 = 0
  · rw [if_pos he]
    have hk : k = 2 * c := by dsimp [c]; omega
    have hS2 : (S : ℤ) = 2 * (2 * c ^ 2) := by rw [hS, hk]; ring
    have hev : Even S := ⟨S / 2, by omega⟩
    exact hev.neg_one_pow
  · rw [if_neg he]
    have hk : k = 2 * c + 1 := by dsimp [c]; omega
    have hS2 : (S : ℤ) = 2 * (2 * c ^ 2 + 2 * c) + 1 := by rw [hS, hk]; ring
    have hodd : Odd S := ⟨S / 2, by omega⟩
    exact hodd.neg_one_pow

private def thetaTerm (a b : ℂ) (k : ℤ) : ℂ :=
  a ^ triPlus k * b ^ triMinus k

private lemma ramanujanTheta_eq_tsum (a b : ℂ) :
    ramanujanTheta a b = ∑' k : ℤ, thetaTerm a b k := rfl

private lemma thetaTerm_monomial (lam q : ℂ) (r1 s1 r2 s2 : ℕ) (n : ℤ) :
    thetaTerm (-(lam ^ r1 * q ^ s1)) (-(lam ^ r2 * q ^ s2)) n =
      (-1 : ℂ) ^ (triPlus n + triMinus n) *
        lam ^ (r1 * triPlus n + r2 * triMinus n) *
        q ^ (s1 * triPlus n + s2 * triMinus n) := by
  dsimp [thetaTerm]
  have h1 : (-(lam ^ r1 * q ^ s1)) ^ triPlus n =
      (-1 : ℂ) ^ triPlus n * lam ^ (r1 * triPlus n) * q ^ (s1 * triPlus n) := by
    rw [show -(lam ^ r1 * q ^ s1) = (-1 : ℂ) * lam ^ r1 * q ^ s1 by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have h2 : (-(lam ^ r2 * q ^ s2)) ^ triMinus n =
      (-1 : ℂ) ^ triMinus n * lam ^ (r2 * triMinus n) * q ^ (s2 * triMinus n) := by
    rw [show -(lam ^ r2 * q ^ s2) = (-1 : ℂ) * lam ^ r2 * q ^ s2 by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [h1, h2]
  calc ((-1 : ℂ) ^ triPlus n * lam ^ (r1 * triPlus n) * q ^ (s1 * triPlus n)) *
        ((-1 : ℂ) ^ triMinus n * lam ^ (r2 * triMinus n) * q ^ (s2 * triMinus n))
      = ((-1 : ℂ) ^ triPlus n * (-1 : ℂ) ^ triMinus n) *
          (lam ^ (r1 * triPlus n) * lam ^ (r2 * triMinus n)) *
          (q ^ (s1 * triPlus n) * q ^ (s2 * triMinus n)) := by ring
    _ = (-1 : ℂ) ^ (triPlus n + triMinus n) *
          lam ^ (r1 * triPlus n + r2 * triMinus n) *
          q ^ (s1 * triPlus n + s2 * triMinus n) := by
        rw [← pow_add, ← pow_add, ← pow_add]

private def eInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => -((k : ℤ) + 1)
  invFun m := if 0 ≤ m then Sum.inl m.natAbs else Sum.inr (m.natAbs - 1)
  left_inv x := by
    cases x with
    | inl k => dsimp
    | inr k =>
      dsimp
      have h : ¬ ((0 : ℤ) ≤ -((k : ℤ) + 1)) := by omega
      rw [if_neg h]
      have ha : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
      rw [ha]
      simp
  right_inv m := by
    dsimp
    by_cases h : 0 ≤ m
    · rw [if_pos h]; dsimp; omega
    · rw [if_neg h]; dsimp; omega

private lemma summable_sum_compl_real {α β : Type*} {f : α ⊕ β → ℝ}
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    Summable f :=
  (h1.hasSum.sum h2.hasSum).summable

private lemma summable_sum_compl {α β : Type*} {f : α ⊕ β → ℂ}
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    Summable f ∧ (∑' x, f x) = (∑' a, f (Sum.inl a)) + (∑' b, f (Sum.inr b)) := by
  have hs := h1.hasSum.sum h2.hasSum
  exact ⟨hs.summable, hs.tsum_eq⟩

private lemma summable_norm_thetaTerm {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable (fun m : ℤ => ‖thetaTerm a b m‖) := by
  set r : ℝ := max ‖a‖ ‖b‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg a) (le_max_left _ _)
  have hr1 : r < 1 := max_lt ha hb
  have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have ha_le : ‖a‖ ≤ r := le_max_left _ _
  have hb_le : ‖b‖ ≤ r := le_max_right _ _
  have hinl : Summable (fun k : ℕ => ‖thetaTerm a b (eInt (Sum.inl k))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
    dsimp [eInt, thetaTerm]
    rw [norm_mul, norm_pow, norm_pow]
    have hk_le : k ≤ triPlus (k : ℤ) := by
      have h2 := two_mul_triPlus (k : ℤ)
      have hsq : (2 : ℤ) * (k : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := by nlinarith
      omega
    have hpow_b : ‖b‖ ^ triMinus (k : ℤ) ≤ 1 := pow_le_one₀ (norm_nonneg b) hb.le
    calc ‖a‖ ^ triPlus (k : ℤ) * ‖b‖ ^ triMinus (k : ℤ)
        ≤ r ^ triPlus (k : ℤ) * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) ha_le _) hpow_b
            (pow_nonneg (norm_nonneg b) _) (pow_nonneg hr0 _)
      _ = r ^ triPlus (k : ℤ) := mul_one _
      _ ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le hk_le
  have hinr : Summable (fun k : ℕ => ‖thetaTerm a b (eInt (Sum.inr k))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
    dsimp [eInt, thetaTerm]
    rw [norm_mul, norm_pow, norm_pow]
    set m : ℤ := -((k : ℤ) + 1)
    have hk_le : k ≤ triMinus m := by
      have h2 := two_mul_triMinus m
      have hsq : (2 : ℤ) * (k : ℤ) ≤ m * (m - 1) := by dsimp [m]; nlinarith
      omega
    have hpow_a : ‖a‖ ^ triPlus m ≤ 1 := pow_le_one₀ (norm_nonneg a) ha.le
    calc ‖a‖ ^ triPlus m * ‖b‖ ^ triMinus m
        ≤ 1 * r ^ triMinus m :=
          mul_le_mul hpow_a (pow_le_pow_left₀ (norm_nonneg b) hb_le _)
            (pow_nonneg (norm_nonneg b) _) zero_le_one
      _ = r ^ triMinus m := one_mul _
      _ ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le hk_le
  have hsum_comp : Summable ((fun m : ℤ => ‖thetaTerm a b m‖) ∘ eInt) :=
    summable_sum_compl_real hinl hinr
  exact (eInt.summable_iff (f := fun m : ℤ => ‖thetaTerm a b m‖)).mp hsum_comp

private lemma summable_thetaTerm {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable (thetaTerm a b) :=
  summable_norm_iff.mp (summable_norm_thetaTerm ha hb)

/-! ### Step 2: Finite and infinite q-Pochhammer convergence and uniform norm bounds -/

private def localQPoch (c q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - c * q ^ k)

private lemma localQPoch_zero (c q : ℂ) : localQPoch c q 0 = 1 := by
  simp [localQPoch]

private lemma localQPoch_succ (c q : ℂ) (n : ℕ) :
    localQPoch c q (n + 1) = localQPoch c q n * (1 - c * q ^ n) := by
  dsimp [localQPoch]
  exact Finset.prod_range_succ _ n

private lemma tendsto_localQPoch (c q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (localQPoch c q) Filter.atTop (nhds (qPochInf c q)) := by
  have hsum_norm : Summable (fun k : ℕ => ‖(-c) * q ^ k‖) := by
    have hg : Summable (fun k : ℕ => ‖c‖ * ‖q‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖c‖
    exact hg.congr (fun k => by rw [norm_mul, norm_neg, norm_pow])
  have hmult : Multipliable (fun k : ℕ => 1 + (-c) * q ^ k) :=
    Complex.multipliable_one_add_of_summable (summable_norm_iff.mp hsum_norm)
  have hmult' : Multipliable (fun k : ℕ => 1 - c * q ^ k) :=
    hmult.congr (fun k => by ring)
  exact hmult'.hasProd_iff_tendsto_nat.mp hmult'.hasProd

private lemma localQPoch_ne_zero_of_lt_one {c q : ℂ} (hc : ‖c‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    localQPoch c q n ≠ 0 := by
  dsimp [localQPoch]
  refine Finset.prod_ne_zero_iff.mpr (fun k _ h0 => ?_)
  have h1 : c * q ^ k = 1 := by linear_combination -h0
  have hn1 : ‖c * q ^ k‖ = 1 := by rw [h1, norm_one]
  have hlt : ‖c * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖c‖ * ‖q‖ ^ k ≤ ‖c‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg c)
      _ = ‖c‖ := mul_one _
      _ < 1 := hc
  linarith

private lemma finite_prod_sub_one_norm_le {z : ℕ → ℂ} (n : ℕ)
    (hsum : (∑ k ∈ Finset.range n, ‖z k‖) ≤ 1 / 3) :
    ‖(∏ k ∈ Finset.range n, (1 + z k)) - 1‖ ≤ 2 * ∑ k ∈ Finset.range n, ‖z k‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum_m : (∑ k ∈ Finset.range m, ‖z k‖) ≤ 1 / 3 := by
      rw [Finset.sum_range_succ] at hsum
      linarith [norm_nonneg (z m)]
    have ihm := ih hsum_m
    set P : ℂ := ∏ k ∈ Finset.range m, (1 + z k)
    have hP_norm : ‖P‖ ≤ 2 := by
      calc ‖P‖ = ‖(P - 1) + 1‖ := by ring_nf
        _ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * (1 / 3) + 1 := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    change ‖P * (1 + z m) - 1‖ ≤ 2 * ((∑ k ∈ Finset.range m, ‖z k‖) + ‖z m‖)
    calc ‖P * (1 + z m) - 1‖
        = ‖(P - 1) + P * z m‖ := by ring_nf
      _ ≤ ‖P - 1‖ + ‖P * z m‖ := norm_add_le _ _
      _ = ‖P - 1‖ + ‖P‖ * ‖z m‖ := by rw [norm_mul]
      _ ≤ 2 * (∑ k ∈ Finset.range m, ‖z k‖) + 2 * ‖z m‖ := by
            nlinarith [norm_nonneg (z m)]
      _ = 2 * ((∑ k ∈ Finset.range m, ‖z k‖) + ‖z m‖) := by ring

private lemma qPochInf_tail_norm_sub_one_le (c q : ℂ) (hq : ‖q‖ < 1)
    (hc : ‖c‖ / (1 - ‖q‖) ≤ 1 / 3) :
    ‖qPochInf c q - 1‖ ≤ 2 * (‖c‖ / (1 - ‖q‖)) := by
  have hsum_norm : Summable (fun k : ℕ => ‖(-c) * q ^ k‖) := by
    have hg : Summable (fun k : ℕ => ‖c‖ * ‖q‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖c‖
    exact hg.congr (fun k => by rw [norm_mul, norm_neg, norm_pow])
  have htsum_eq : (∑' k : ℕ, ‖(-c) * q ^ k‖) = ‖c‖ / (1 - ‖q‖) := by
    have h1 : (fun k : ℕ => ‖(-c) * q ^ k‖) = (fun k : ℕ => ‖c‖ * ‖q‖ ^ k) := by
      ext k; rw [norm_mul, norm_neg, norm_pow]
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
  have htend : Filter.Tendsto
      (fun n : ℕ => ‖localQPoch c q n - 1‖) Filter.atTop (nhds ‖qPochInf c q - 1‖) :=
    ((tendsto_localQPoch c q hq).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall (fun n => ?_))
  have hpart_le : (∑ k ∈ Finset.range n, ‖(-c) * q ^ k‖) ≤ ‖c‖ / (1 - ‖q‖) := by
    rw [← htsum_eq]
    exact hsum_norm.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _)
  have hrew : localQPoch c q n = ∏ k ∈ Finset.range n, (1 + (-c) * q ^ k) := by
    dsimp [localQPoch]; congr 1; ext k; ring
  rw [hrew]
  exact le_trans (finite_prod_sub_one_norm_le n (le_trans hpart_le hc)) (by linarith)

private lemma qPochInf_ne_zero_of_lt_one {c q : ℂ} (hc : ‖c‖ < 1) (hq : ‖q‖ < 1) :
    qPochInf c q ≠ 0 := by
  have htend0 : Filter.Tendsto
      (fun N : ℕ => ‖c * q ^ N‖ / (1 - ‖q‖)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (‖c‖ / (1 - ‖q‖)) * ‖q‖ ^ N)
        Filter.atTop (nhds ((‖c‖ / (1 - ‖q‖)) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul _
    rw [mul_zero] at h1
    refine h1.congr (fun N => ?_)
    rw [norm_mul, norm_pow]; ring
  have hmem : Set.Iic (1 / 3 : ℝ) ∈ nhds (0 : ℝ) := Iic_mem_nhds (by norm_num)
  obtain ⟨N0, hN0⟩ := (htend0.eventually hmem).exists
  have htail_le := qPochInf_tail_norm_sub_one_le (c * q ^ N0) q hq hN0
  have htail_ne : qPochInf (c * q ^ N0) q ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at htail_le
    linarith
  have ht1 : Filter.Tendsto (fun n : ℕ => localQPoch c q (N0 + n))
      Filter.atTop (nhds (qPochInf c q)) := by
    have hcomp := (tendsto_localQPoch c q hq).comp (Filter.tendsto_add_atTop_nat N0)
    exact hcomp.congr (fun n => by dsimp; rw [add_comm])
  have ht2 : Filter.Tendsto
      (fun n : ℕ => localQPoch c q N0 * localQPoch (c * q ^ N0) q n)
      Filter.atTop (nhds (localQPoch c q N0 * qPochInf (c * q ^ N0) q)) :=
    (tendsto_localQPoch (c * q ^ N0) q hq).const_mul _
  have hcongr : ∀ n : ℕ,
      localQPoch c q (N0 + n) = localQPoch c q N0 * localQPoch (c * q ^ N0) q n := by
    intro n
    dsimp [localQPoch]
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [pow_add]; ring
  simp_rw [hcongr] at ht1
  have hsplit : qPochInf c q = localQPoch c q N0 * qPochInf (c * q ^ N0) q :=
    tendsto_nhds_unique ht1 ht2
  rw [hsplit]
  exact mul_ne_zero (localQPoch_ne_zero_of_lt_one hc hq N0) htail_ne

private lemma exists_localQPoch_norm_bounds {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ ‖localQPoch q q n‖ ∧ ‖localQPoch q q n‖ ≤ M := by
  let u : ℕ → ℝ := fun n => ‖localQPoch q q n‖
  set L : ℝ := ‖qPochInf q q‖
  have hu_pos : ∀ n : ℕ, 0 < u n :=
    fun n => norm_pos_iff.mpr (localQPoch_ne_zero_of_lt_one hq hq n)
  have hL_pos : 0 < L := norm_pos_iff.mpr (qPochInf_ne_zero_of_lt_one hq hq)
  have htend : Filter.Tendsto u Filter.atTop (nhds L) := (tendsto_localQPoch q q hq).norm
  have hev : ∀ᶠ n : ℕ in Filter.atTop, L / 2 ≤ u n ∧ u n ≤ L + 1 :=
    htend.eventually (Icc_mem_nhds (by linarith : L / 2 < L) (by linarith : L < L + 1))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let s : Finset ℕ := Finset.range (N0 + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N0)⟩
  let m0 : ℝ := s.inf' hs u
  let M0 : ℝ := s.sup' hs u
  have hm0_pos : 0 < m0 := (Finset.lt_inf'_iff hs).mpr (fun k _ => hu_pos k)
  refine ⟨min m0 (L / 2), max M0 (L + 1), lt_min hm0_pos (by linarith), fun n => ?_⟩
  by_cases hn : N0 ≤ n
  · exact ⟨le_trans (min_le_right _ _) (hN0 n hn).1,
      le_trans (hN0 n hn).2 (le_max_right _ _)⟩
  · have hmem : n ∈ s := Finset.mem_range.mpr (by omega)
    exact ⟨le_trans (min_le_left _ _) (Finset.inf'_le u hmem),
      le_trans (Finset.le_sup' u hmem) (le_max_left _ _)⟩

/-! ### Step 3: Gaussian q-binomials and Cauchy's finite / infinite Jacobi triple product -/

private def qBinom (q : ℂ) : ℕ → ℤ → ℂ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => qBinom q n (k - 1) + q ^ k.toNat * qBinom q n k

private lemma qBinom_eq_zero_of_neg (q : ℂ) : ∀ (n : ℕ) {k : ℤ}, k < 0 → qBinom q n k = 0
  | 0, k, hk => if_neg (by omega)
  | n + 1, k, hk => by
    dsimp [qBinom]
    rw [qBinom_eq_zero_of_neg q n (by omega : k - 1 < 0),
      qBinom_eq_zero_of_neg q n hk, mul_zero, add_zero]

private lemma qBinom_eq_zero_of_gt (q : ℂ) : ∀ (n : ℕ) {k : ℤ}, (n : ℤ) < k → qBinom q n k = 0
  | 0, k, hk => if_neg (by omega)
  | n + 1, k, hk => by
    dsimp [qBinom]
    push_cast at hk
    rw [qBinom_eq_zero_of_gt q n (by omega : (n : ℤ) < k - 1),
      qBinom_eq_zero_of_gt q n (by omega : (n : ℤ) < k), mul_zero, add_zero]

private lemma qBinom_zero_right (q : ℂ) : ∀ n : ℕ, qBinom q n 0 = 1
  | 0 => rfl
  | n + 1 => by
    dsimp [qBinom]
    rw [qBinom_eq_zero_of_neg q n (by norm_num : (-1 : ℤ) < 0), qBinom_zero_right q n]
    simp

private lemma qBinom_self (q : ℂ) : ∀ n : ℕ, qBinom q n (n : ℤ) = 1
  | 0 => rfl
  | n + 1 => by
    dsimp [qBinom]
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, qBinom_self q n,
      qBinom_eq_zero_of_gt q n (by omega : (n : ℤ) < (n : ℤ) + 1), mul_zero, add_zero]

private lemma qBinom_dual_pascal (q : ℂ) : ∀ (n : ℕ) (k : ℤ),
    qBinom q (n + 1) k = q ^ ((n : ℤ) + 1 - k).toNat * qBinom q n (k - 1) + qBinom q n k
  | 0, k => by
    dsimp [qBinom]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · have hne1 : k - 1 ≠ 0 := by omega
        rw [if_neg hk0, if_neg hne1]
        simp
  | m + 1, k => by
    have ih1 := qBinom_dual_pascal q m (k - 1)
    have ih2 := qBinom_dual_pascal q m k
    have hL : qBinom q (m + 2) k =
        (q ^ ((m : ℤ) + 2 - k).toNat * qBinom q m (k - 2) + qBinom q m (k - 1)) +
          q ^ k.toNat * (q ^ ((m : ℤ) + 1 - k).toNat * qBinom q m (k - 1) + qBinom q m k) := by
      change qBinom q (m + 1) (k - 1) + q ^ k.toNat * qBinom q (m + 1) k = _
      rw [ih1, ih2, show (m : ℤ) + 1 - (k - 1) = (m : ℤ) + 2 - k by ring,
        show k - 1 - 1 = k - 2 by ring]
    have hR : q ^ (((m + 1 : ℕ) : ℤ) + 1 - k).toNat * qBinom q (m + 1) (k - 1) +
          qBinom q (m + 1) k =
        q ^ ((m : ℤ) + 2 - k).toNat *
            (qBinom q m (k - 2) + q ^ (k - 1).toNat * qBinom q m (k - 1)) +
          (qBinom q m (k - 1) + q ^ k.toNat * qBinom q m k) := by
      have hr1 : qBinom q (m + 1) (k - 1) =
          qBinom q m (k - 2) + q ^ (k - 1).toNat * qBinom q m (k - 1) := by
        dsimp [qBinom]; rw [show k - 1 - 1 = k - 2 by ring]
      have hr2 : qBinom q (m + 1) k = qBinom q m (k - 1) + q ^ k.toNat * qBinom q m k := rfl
      rw [show ((m + 1 : ℕ) : ℤ) + 1 - k = (m : ℤ) + 2 - k by push_cast; ring, hr1, hr2]
    have hmid : q ^ k.toNat * (q ^ ((m : ℤ) + 1 - k).toNat * qBinom q m (k - 1)) =
        q ^ ((m : ℤ) + 2 - k).toNat * (q ^ (k - 1).toNat * qBinom q m (k - 1)) := by
      by_cases hlt : k - 1 < 0
      · rw [qBinom_eq_zero_of_neg q m hlt]; simp
      · by_cases hgt : (m : ℤ) < k - 1
        · rw [qBinom_eq_zero_of_gt q m hgt]; simp
        · have hexp : k.toNat + ((m : ℤ) + 1 - k).toNat =
              ((m : ℤ) + 2 - k).toNat + (k - 1).toNat := by omega
          calc q ^ k.toNat * (q ^ ((m : ℤ) + 1 - k).toNat * qBinom q m (k - 1))
              = (q ^ k.toNat * q ^ ((m : ℤ) + 1 - k).toNat) * qBinom q m (k - 1) := by ring
            _ = q ^ (k.toNat + ((m : ℤ) + 1 - k).toNat) * qBinom q m (k - 1) := by rw [← pow_add]
            _ = q ^ (((m : ℤ) + 2 - k).toNat + (k - 1).toNat) * qBinom q m (k - 1) := by rw [hexp]
            _ = (q ^ ((m : ℤ) + 2 - k).toNat * q ^ (k - 1).toNat) * qBinom q m (k - 1) := by
                rw [pow_add]
            _ = q ^ ((m : ℤ) + 2 - k).toNat * (q ^ (k - 1).toNat * qBinom q m (k - 1)) := by ring
    rw [hL, hR]
    linear_combination hmid

private lemma qBinom_mul_localQPoch (q : ℂ) :
    ∀ (n i j : ℕ), i + j = n →
      qBinom q n (i : ℤ) * localQPoch q q i * localQPoch q q j = localQPoch q q n
  | 0, i, j, hij => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [qBinom, localQPoch]
  | m + 1, 0, j, hij => by
    have hj : j = m + 1 := by omega
    subst hj
    rw [Nat.cast_zero, qBinom_zero_right, localQPoch_zero, one_mul, one_mul]
  | m + 1, i + 1, 0, hij => by
    have hi : i + 1 = m + 1 := by omega
    rw [hi, qBinom_self, localQPoch_zero, one_mul, mul_one]
  | m + 1, i + 1, j + 1, hij => by
    have hij1 : i + (j + 1) = m := by omega
    have hij2 : (i + 1) + j = m := by omega
    have ih1 := qBinom_mul_localQPoch q m i (j + 1) hij1
    have ih2 := qBinom_mul_localQPoch q m (i + 1) j hij2
    have hqb : qBinom q (m + 1) ((i + 1 : ℕ) : ℤ) =
        qBinom q m (i : ℤ) + q ^ (i + 1) * qBinom q m ((i + 1 : ℕ) : ℤ) := by
      dsimp [qBinom]
      have h1 : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
      rw [h1]
    have hpi : localQPoch q q (i + 1) = localQPoch q q i * (1 - q ^ (i + 1)) := by
      rw [localQPoch_succ, pow_succ']
    have hpj : localQPoch q q (j + 1) = localQPoch q q j * (1 - q ^ (j + 1)) := by
      rw [localQPoch_succ, pow_succ']
    have hpm : localQPoch q q (m + 1) = localQPoch q q m * (1 - q ^ (m + 1)) := by
      rw [localQPoch_succ, pow_succ']
    have hpow_m : q ^ (m + 1) = q ^ (i + 1) * q ^ (j + 1) := by
      rw [← pow_add, show (i + 1) + (j + 1) = m + 1 by omega]
    rw [hqb, add_mul, add_mul]
    have ht1 : qBinom q m (i : ℤ) * localQPoch q q (i + 1) * localQPoch q q (j + 1) =
        localQPoch q q m * (1 - q ^ (i + 1)) := by
      calc qBinom q m (i : ℤ) * localQPoch q q (i + 1) * localQPoch q q (j + 1)
          = (qBinom q m (i : ℤ) * localQPoch q q i * localQPoch q q (j + 1)) *
              (1 - q ^ (i + 1)) := by rw [hpi]; ring
        _ = localQPoch q q m * (1 - q ^ (i + 1)) := by rw [ih1]
    have ht2 : q ^ (i + 1) * qBinom q m ((i + 1 : ℕ) : ℤ) *
          localQPoch q q (i + 1) * localQPoch q q (j + 1) =
        q ^ (i + 1) * localQPoch q q m * (1 - q ^ (j + 1)) := by
      calc q ^ (i + 1) * qBinom q m ((i + 1 : ℕ) : ℤ) *
              localQPoch q q (i + 1) * localQPoch q q (j + 1)
          = q ^ (i + 1) * (qBinom q m ((i + 1 : ℕ) : ℤ) * localQPoch q q (i + 1) *
              localQPoch q q j) * (1 - q ^ (j + 1)) := by rw [hpj]; ring
        _ = q ^ (i + 1) * localQPoch q q m * (1 - q ^ (j + 1)) := by rw [ih2]
    rw [ht1, ht2, hpm, hpow_m]
    ring

private lemma summable_finite_jtp_term (a b : ℂ) (M N : ℕ) :
    Summable (fun m : ℤ => qBinom (a * b) (M + N) ((N : ℤ) + m) * thetaTerm a b m) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (M : ℤ)) (fun m hm => ?_)
  rw [Finset.mem_Icc, not_and_or] at hm
  rcases hm with hlt | hgt
  · rw [qBinom_eq_zero_of_neg (a * b) (M + N) (by omega : (N : ℤ) + m < 0), zero_mul]
  · rw [qBinom_eq_zero_of_gt (a * b) (M + N) (by omega : ((M + N : ℕ) : ℤ) < (N : ℤ) + m),
      zero_mul]

private lemma finite_jtp (a b : ℂ) : ∀ (M N : ℕ),
    localQPoch (-a) (a * b) M * localQPoch (-b) (a * b) N =
      ∑' m : ℤ, qBinom (a * b) (M + N) ((N : ℤ) + m) * thetaTerm a b m
  | 0, 0 => by
    rw [localQPoch_zero, localQPoch_zero, mul_one, Nat.add_zero, Nat.cast_zero]
    have hsingle : (∑' m : ℤ, qBinom (a * b) 0 ((0 : ℤ) + m) * thetaTerm a b m) =
        qBinom (a * b) 0 0 * thetaTerm a b 0 := by
      refine tsum_eq_single (0 : ℤ) (fun m hm => ?_)
      dsimp [qBinom]
      rw [zero_add, if_neg hm, zero_mul]
    rw [hsingle]
    simp [qBinom, thetaTerm, triPlus, triMinus]
  | 0, N + 1 => by
    have ih := finite_jtp a b 0 N
    rw [localQPoch_zero, one_mul, zero_add] at ih ⊢
    rw [localQPoch_succ, ih, show 1 - (-b) * (a * b) ^ N = 1 + b * (a * b) ^ N by ring,
      mul_add, mul_one]
    have hs1 : Summable (fun m : ℤ => qBinom (a * b) N ((N : ℤ) + m) * thetaTerm a b m) := by
      simpa using summable_finite_jtp_term a b 0 N
    have hmul_tsum :
        (∑' m : ℤ, qBinom (a * b) N ((N : ℤ) + m) * thetaTerm a b m) * (b * (a * b) ^ N) =
          ∑' m : ℤ, (b * (a * b) ^ N) * (qBinom (a * b) N ((N : ℤ) + m) * thetaTerm a b m) := by
      rw [mul_comm, tsum_mul_left]
    rw [hmul_tsum]
    let g : ℤ → ℂ := fun m =>
      (b * (a * b) ^ N) * (qBinom (a * b) N ((N : ℤ) + m) * thetaTerm a b m)
    have hreindex : (∑' m : ℤ, g (m + 1)) = ∑' m : ℤ, g m :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (f := g)
    rw [← hreindex]
    have hpt : ∀ m : ℤ,
        g (m + 1) =
          ((a * b) ^ ((N : ℤ) + 1 + m).toNat * qBinom (a * b) N ((N : ℤ) + 1 + m)) *
            thetaTerm a b m := by
      intro m
      dsimp [g]
      rw [show (N : ℤ) + (m + 1) = (N : ℤ) + 1 + m by ring]
      by_cases hneg : (N : ℤ) + 1 + m < 0
      · rw [qBinom_eq_zero_of_neg (a * b) N hneg]; simp
      · have hnn : 0 ≤ (N : ℤ) + 1 + m := by omega
        have he_a : N + triPlus (m + 1) = ((N : ℤ) + 1 + m).toNat + triPlus m := by
          have h1 := two_mul_triPlus (m + 1)
          have h2 := two_mul_triPlus m
          have hto : (((N : ℤ) + 1 + m).toNat : ℤ) = (N : ℤ) + 1 + m := Int.toNat_of_nonneg hnn
          have hz : (2 : ℤ) * ((N + triPlus (m + 1) : ℕ) : ℤ) =
              (2 : ℤ) * ((((N : ℤ) + 1 + m).toNat + triPlus m : ℕ) : ℤ) := by
            push_cast
            rw [hto]
            linear_combination h1 - h2
          omega
        have he_b : 1 + N + triMinus (m + 1) = ((N : ℤ) + 1 + m).toNat + triMinus m := by
          have h1 := two_mul_triMinus (m + 1)
          have h2 := two_mul_triMinus m
          have hto : (((N : ℤ) + 1 + m).toNat : ℤ) = (N : ℤ) + 1 + m := Int.toNat_of_nonneg hnn
          have hz : (2 : ℤ) * ((1 + N + triMinus (m + 1) : ℕ) : ℤ) =
              (2 : ℤ) * ((((N : ℤ) + 1 + m).toNat + triMinus m : ℕ) : ℤ) := by
            push_cast
            rw [hto]
            linear_combination h1 - h2
          omega
        have hmon : (b * (a * b) ^ N) * thetaTerm a b (m + 1) =
            (a * b) ^ ((N : ℤ) + 1 + m).toNat * thetaTerm a b m := by
          dsimp [thetaTerm]
          rw [mul_pow, mul_pow]
          calc (b * (a ^ N * b ^ N)) * (a ^ triPlus (m + 1) * b ^ triMinus (m + 1))
              = (a ^ N * a ^ triPlus (m + 1)) * (b ^ 1 * b ^ N * b ^ triMinus (m + 1)) := by
                rw [pow_one]; ring
            _ = a ^ (N + triPlus (m + 1)) * b ^ (1 + N + triMinus (m + 1)) := by
                rw [← pow_add, ← pow_add, ← pow_add]
            _ = a ^ (((N : ℤ) + 1 + m).toNat + triPlus m) *
                  b ^ (((N : ℤ) + 1 + m).toNat + triMinus m) := by rw [he_a, he_b]
            _ = (a ^ ((N : ℤ) + 1 + m).toNat * b ^ ((N : ℤ) + 1 + m).toNat) *
                  (a ^ triPlus m * b ^ triMinus m) := by rw [pow_add, pow_add]; ring
        calc (b * (a * b) ^ N) * (qBinom (a * b) N ((N : ℤ) + 1 + m) * thetaTerm a b (m + 1))
            = qBinom (a * b) N ((N : ℤ) + 1 + m) * ((b * (a * b) ^ N) * thetaTerm a b (m + 1)) := by
                ring
          _ = qBinom (a * b) N ((N : ℤ) + 1 + m) *
                ((a * b) ^ ((N : ℤ) + 1 + m).toNat * thetaTerm a b m) := by rw [hmon]
          _ = ((a * b) ^ ((N : ℤ) + 1 + m).toNat * qBinom (a * b) N ((N : ℤ) + 1 + m)) *
                thetaTerm a b m := by ring
    simp_rw [hpt]
    have hs2 : Summable (fun m : ℤ =>
        ((a * b) ^ ((N : ℤ) + 1 + m).toNat * qBinom (a * b) N ((N : ℤ) + 1 + m)) *
          thetaTerm a b m) := by
      have hg_sum : Summable (g ∘ Equiv.addRight (1 : ℤ)) :=
        ((Equiv.addRight (1 : ℤ)).summable_iff (f := g)).mpr (hs1.mul_left (b * (a * b) ^ N))
      exact hg_sum.congr (fun m => hpt m)
    rw [← hs1.tsum_add hs2]
    congr 1; ext m
    rw [← add_mul]
    congr 1
    dsimp [qBinom]
    rw [show (N : ℤ) + 1 + m - 1 = (N : ℤ) + m by ring]
  | M + 1, N => by
    have ih := finite_jtp a b M N
    rw [localQPoch_succ, show localQPoch (-a) (a * b) M * (1 - (-a) * (a * b) ^ M) *
          localQPoch (-b) (a * b) N =
        (localQPoch (-a) (a * b) M * localQPoch (-b) (a * b) N) * (1 + a * (a * b) ^ M) by ring,
      ih, mul_add, mul_one]
    have hs1 := summable_finite_jtp_term a b M N
    have hmul_tsum :
        (∑' m : ℤ, qBinom (a * b) (M + N) ((N : ℤ) + m) * thetaTerm a b m) *
            (a * (a * b) ^ M) =
          ∑' m : ℤ, (a * (a * b) ^ M) *
            (qBinom (a * b) (M + N) ((N : ℤ) + m) * thetaTerm a b m) := by
      rw [mul_comm, tsum_mul_left]
    rw [hmul_tsum]
    let g : ℤ → ℂ := fun m =>
      (a * (a * b) ^ M) * (qBinom (a * b) (M + N) ((N : ℤ) + m) * thetaTerm a b m)
    have hreindex : (∑' m : ℤ, g (m - 1)) = ∑' m : ℤ, g m :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (f := g)
    rw [← hreindex]
    have hpt : ∀ m : ℤ,
        g (m - 1) =
          ((a * b) ^ ((M : ℤ) + 1 - m).toNat * qBinom (a * b) (M + N) ((N : ℤ) + m - 1)) *
            thetaTerm a b m := by
      intro m
      dsimp [g]
      rw [show (N : ℤ) + (m - 1) = (N : ℤ) + m - 1 by ring]
      by_cases hgt : (M : ℤ) + 1 - m < 0
      · rw [qBinom_eq_zero_of_gt (a * b) (M + N) (by omega : ((M + N : ℕ) : ℤ) < (N : ℤ) + m - 1)]
        simp
      · have hnn : 0 ≤ (M : ℤ) + 1 - m := by omega
        have hto : (((M : ℤ) + 1 - m).toNat : ℤ) = (M : ℤ) + 1 - m := Int.toNat_of_nonneg hnn
        have he_a : 1 + M + triPlus (m - 1) = ((M : ℤ) + 1 - m).toNat + triPlus m := by
          have h1 := two_mul_triPlus (m - 1)
          have h2 := two_mul_triPlus m
          have hz : (2 : ℤ) * ((1 + M + triPlus (m - 1) : ℕ) : ℤ) =
              (2 : ℤ) * ((((M : ℤ) + 1 - m).toNat + triPlus m : ℕ) : ℤ) := by
            push_cast; rw [hto]; linear_combination h1 - h2
          omega
        have he_b : M + triMinus (m - 1) = ((M : ℤ) + 1 - m).toNat + triMinus m := by
          have h1 := two_mul_triMinus (m - 1)
          have h2 := two_mul_triMinus m
          have hz : (2 : ℤ) * ((M + triMinus (m - 1) : ℕ) : ℤ) =
              (2 : ℤ) * ((((M : ℤ) + 1 - m).toNat + triMinus m : ℕ) : ℤ) := by
            push_cast; rw [hto]; linear_combination h1 - h2
          omega
        have hmon : (a * (a * b) ^ M) * thetaTerm a b (m - 1) =
            (a * b) ^ ((M : ℤ) + 1 - m).toNat * thetaTerm a b m := by
          dsimp [thetaTerm]
          rw [mul_pow, mul_pow]
          calc (a * (a ^ M * b ^ M)) * (a ^ triPlus (m - 1) * b ^ triMinus (m - 1))
              = (a ^ 1 * a ^ M * a ^ triPlus (m - 1)) * (b ^ M * b ^ triMinus (m - 1)) := by
                rw [pow_one]; ring
            _ = a ^ (1 + M + triPlus (m - 1)) * b ^ (M + triMinus (m - 1)) := by
                rw [← pow_add, ← pow_add, ← pow_add]
            _ = a ^ (((M : ℤ) + 1 - m).toNat + triPlus m) *
                  b ^ (((M : ℤ) + 1 - m).toNat + triMinus m) := by rw [he_a, he_b]
            _ = (a ^ ((M : ℤ) + 1 - m).toNat * b ^ ((M : ℤ) + 1 - m).toNat) *
                  (a ^ triPlus m * b ^ triMinus m) := by rw [pow_add, pow_add]; ring
        calc (a * (a * b) ^ M) *
                (qBinom (a * b) (M + N) ((N : ℤ) + m - 1) * thetaTerm a b (m - 1))
            = qBinom (a * b) (M + N) ((N : ℤ) + m - 1) *
                ((a * (a * b) ^ M) * thetaTerm a b (m - 1)) := by ring
          _ = qBinom (a * b) (M + N) ((N : ℤ) + m - 1) *
                ((a * b) ^ ((M : ℤ) + 1 - m).toNat * thetaTerm a b m) := by rw [hmon]
          _ = ((a * b) ^ ((M : ℤ) + 1 - m).toNat * qBinom (a * b) (M + N) ((N : ℤ) + m - 1)) *
                thetaTerm a b m := by ring
    simp_rw [hpt]
    have hs2 : Summable (fun m : ℤ =>
        ((a * b) ^ ((M : ℤ) + 1 - m).toNat * qBinom (a * b) (M + N) ((N : ℤ) + m - 1)) *
          thetaTerm a b m) := by
      have hg_sum : Summable (g ∘ Equiv.subRight (1 : ℤ)) :=
        ((Equiv.subRight (1 : ℤ)).summable_iff (f := g)).mpr (hs1.mul_left (a * (a * b) ^ M))
      exact hg_sum.congr (fun m => hpt m)
    rw [← hs1.tsum_add hs2]
    congr 1; ext m
    rw [show M + 1 + N = (M + N) + 1 by omega, qBinom_dual_pascal]
    rw [show ((M + N : ℕ) : ℤ) + 1 - ((N : ℤ) + m) = (M : ℤ) + 1 - m by push_cast; ring]
    ring

private lemma jacobi_triple_product {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    qPochInf (-a) (a * b) * qPochInf (-b) (a * b) * qPochInf (a * b) (a * b) =
      ramanujanTheta a b := by
  set q : ℂ := a * b
  have hq : ‖q‖ < 1 := by
    dsimp [q]; rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hb.le (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  have hqP_ne : qPochInf q q ≠ 0 := qPochInf_ne_zero_of_lt_one hq hq
  obtain ⟨m_lo, M_hi, hm_pos, hbounds⟩ := exists_localQPoch_norm_bounds hq
  have hC_nonneg : 0 ≤ M_hi / (m_lo * m_lo) := by
    have hM_nn : 0 ≤ M_hi := le_trans (norm_nonneg _) (hbounds 0).2
    exact div_nonneg hM_nn (mul_nonneg hm_pos.le hm_pos.le)
  have hqb_le : ∀ (N : ℕ) (m : ℤ), ‖qBinom q (2 * N) ((N : ℤ) + m)‖ ≤ M_hi / (m_lo * m_lo) := by
    intro N m
    by_cases hneg : (N : ℤ) + m < 0
    · rw [qBinom_eq_zero_of_neg q (2 * N) hneg, norm_zero]; exact hC_nonneg
    · by_cases hgt : ((2 * N : ℕ) : ℤ) < (N : ℤ) + m
      · rw [qBinom_eq_zero_of_gt q (2 * N) hgt, norm_zero]; exact hC_nonneg
      · set i : ℕ := ((N : ℤ) + m).toNat
        set j : ℕ := ((N : ℤ) - m).toNat
        have hi_cast : (i : ℤ) = (N : ℤ) + m := Int.toNat_of_nonneg (by omega)
        have hij : i + j = 2 * N := by omega
        have hid := qBinom_mul_localQPoch q (2 * N) i j hij
        rw [hi_cast] at hid
        have hnorm_id : ‖qBinom q (2 * N) ((N : ℤ) + m)‖ *
            (‖localQPoch q q i‖ * ‖localQPoch q q j‖) = ‖localQPoch q q (2 * N)‖ := by
          calc ‖qBinom q (2 * N) ((N : ℤ) + m)‖ * (‖localQPoch q q i‖ * ‖localQPoch q q j‖)
              = ‖qBinom q (2 * N) ((N : ℤ) + m) * localQPoch q q i * localQPoch q q j‖ := by
                rw [norm_mul, norm_mul]; ring
            _ = ‖localQPoch q q (2 * N)‖ := by rw [hid]
        have hden_ge : m_lo * m_lo ≤ ‖localQPoch q q i‖ * ‖localQPoch q q j‖ :=
          mul_le_mul (hbounds i).1 (hbounds j).1 hm_pos.le
            (le_trans hm_pos.le (hbounds i).1)
        have hden_pos : 0 < m_lo * m_lo := mul_pos hm_pos hm_pos
        rw [le_div_iff₀ hden_pos]
        calc ‖qBinom q (2 * N) ((N : ℤ) + m)‖ * (m_lo * m_lo)
            ≤ ‖qBinom q (2 * N) ((N : ℤ) + m)‖ * (‖localQPoch q q i‖ * ‖localQPoch q q j‖) :=
              mul_le_mul_of_nonneg_left hden_ge (norm_nonneg _)
          _ = ‖localQPoch q q (2 * N)‖ := hnorm_id
          _ ≤ M_hi := (hbounds (2 * N)).2
  have hqb_tend : ∀ m : ℤ,
      Filter.Tendsto (fun N : ℕ => qBinom q (2 * N) ((N : ℤ) + m))
        Filter.atTop (nhds ((qPochInf q q)⁻¹)) := by
    intro m
    have ht_2N : Filter.Tendsto (fun N : ℕ => localQPoch q q (2 * N))
        Filter.atTop (nhds (qPochInf q q)) := by
      refine (tendsto_localQPoch q q hq).comp ?_
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b, fun n hn => by omega⟩
    have ht_i : Filter.Tendsto (fun N : ℕ => localQPoch q q ((N : ℤ) + m).toNat)
        Filter.atTop (nhds (qPochInf q q)) := by
      refine (tendsto_localQPoch q q hq).comp ?_
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b + m.natAbs, fun n hn => by omega⟩
    have ht_j : Filter.Tendsto (fun N : ℕ => localQPoch q q ((N : ℤ) - m).toNat)
        Filter.atTop (nhds (qPochInf q q)) := by
      refine (tendsto_localQPoch q q hq).comp ?_
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b + m.natAbs, fun n hn => by omega⟩
    have ht_quot : Filter.Tendsto
        (fun N : ℕ => localQPoch q q (2 * N) /
          (localQPoch q q ((N : ℤ) + m).toNat * localQPoch q q ((N : ℤ) - m).toNat))
        Filter.atTop
        (nhds (qPochInf q q / (qPochInf q q * qPochInf q q))) :=
      ht_2N.div (ht_i.mul ht_j) (mul_ne_zero hqP_ne hqP_ne)
    have hlim_eq : qPochInf q q / (qPochInf q q * qPochInf q q) = (qPochInf q q)⁻¹ := by
      field_simp [hqP_ne]
    rw [hlim_eq] at ht_quot
    refine ht_quot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m.natAbs] with N hN
    set i : ℕ := ((N : ℤ) + m).toNat
    set j : ℕ := ((N : ℤ) - m).toNat
    have hi_cast : (i : ℤ) = (N : ℤ) + m := Int.toNat_of_nonneg (by omega)
    have hij : i + j = 2 * N := by omega
    have hid := qBinom_mul_localQPoch q (2 * N) i j hij
    rw [hi_cast] at hid
    have hi_ne := localQPoch_ne_zero_of_lt_one hq hq i
    have hj_ne := localQPoch_ne_zero_of_lt_one hq hq j
    rw [div_eq_iff (mul_ne_zero hi_ne hj_ne)]
    linear_combination -hid
  let F : ℕ → ℤ → ℂ := fun N m => qBinom q (2 * N) ((N : ℤ) + m) * thetaTerm a b m
  let G : ℤ → ℂ := fun m => (qPochInf q q)⁻¹ * thetaTerm a b m
  let Bnd : ℤ → ℝ := fun m => (M_hi / (m_lo * m_lo)) * ‖thetaTerm a b m‖
  have hBnd_sum : Summable Bnd := (summable_norm_thetaTerm ha hb).mul_left _
  have hpt_tend : ∀ m : ℤ, Filter.Tendsto (fun N => F N m) Filter.atTop (nhds (G m)) :=
    fun m => (hqb_tend m).mul_const (thetaTerm a b m)
  have hF_le : ∀ᶠ N : ℕ in Filter.atTop, ∀ m : ℤ, ‖F N m‖ ≤ Bnd m := by
    refine Filter.Eventually.of_forall (fun N m => ?_)
    dsimp [F, Bnd]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hqb_le N m) (norm_nonneg _)
  have htend_rhs : Filter.Tendsto (fun N : ℕ => ∑' m : ℤ, F N m)
      Filter.atTop (nhds (∑' m : ℤ, G m)) :=
    tendsto_tsum_of_dominated_convergence hBnd_sum hpt_tend hF_le
  have htend_lhs : Filter.Tendsto (fun N : ℕ => localQPoch (-a) q N * localQPoch (-b) q N)
      Filter.atTop (nhds (qPochInf (-a) q * qPochInf (-b) q)) :=
    (tendsto_localQPoch (-a) q hq).mul (tendsto_localQPoch (-b) q hq)
  have hFN_eq : ∀ N : ℕ, localQPoch (-a) q N * localQPoch (-b) q N = ∑' m : ℤ, F N m := by
    intro N
    have hf := finite_jtp a b N N
    rwa [show N + N = 2 * N by omega] at hf
  simp_rw [← hFN_eq] at htend_rhs
  have hlim_unique : qPochInf (-a) q * qPochInf (-b) q = ∑' m : ℤ, G m :=
    tendsto_nhds_unique htend_lhs htend_rhs
  have hG_tsum : (∑' m : ℤ, G m) = (qPochInf q q)⁻¹ * ramanujanTheta a b := by
    dsimp [G]
    rw [tsum_mul_left, ramanujanTheta_eq_tsum]
  rw [hG_tsum] at hlim_unique
  rw [hlim_unique, mul_comm ((qPochInf q q)⁻¹), mul_assoc, inv_mul_cancel₀ hqP_ne, mul_one]

private lemma euler_pentagonal {Q : ℂ} (hQ : ‖Q‖ < 1) :
    qPochInf Q Q = ramanujanTheta (-Q) (-(Q ^ 2)) := by
  have hQ2 : ‖-(Q ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    calc ‖Q‖ ^ 2 ≤ ‖Q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg Q) hQ.le (by omega)
      _ = ‖Q‖ := pow_one _
      _ < 1 := hQ
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]
    calc ‖Q‖ ^ 3 ≤ ‖Q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg Q) hQ.le (by omega)
      _ = ‖Q‖ := pow_one _
      _ < 1 := hQ
  have hjtp := jacobi_triple_product (a := -Q) (b := -(Q ^ 2)) (by simpa using hQ) hQ2
  rw [neg_neg, neg_neg, show (-Q) * (-(Q ^ 2)) = Q ^ 3 by ring] at hjtp
  rw [← hjtp]
  have hfin : ∀ N : ℕ,
      localQPoch Q Q (3 * N) =
        localQPoch Q (Q ^ 3) N * localQPoch (Q ^ 2) (Q ^ 3) N * localQPoch (Q ^ 3) (Q ^ 3) N := by
    intro N
    induction N with
    | zero => simp [localQPoch]
    | succ n ih =>
      rw [show 3 * (n + 1) = 3 * n + 3 by omega,
        localQPoch_succ Q Q (3 * n + 2),
        localQPoch_succ Q Q (3 * n + 1),
        localQPoch_succ Q Q (3 * n),
        ih,
        localQPoch_succ Q (Q ^ 3) n,
        localQPoch_succ (Q ^ 2) (Q ^ 3) n,
        localQPoch_succ (Q ^ 3) (Q ^ 3) n]
      have hp1 : Q * Q ^ (3 * n) = Q * (Q ^ 3) ^ n := by rw [← pow_mul]
      have hp2 : Q * Q ^ (3 * n + 1) = Q ^ 2 * (Q ^ 3) ^ n := by
        rw [pow_add, pow_one, ← pow_mul]; ring
      have hp3 : Q * Q ^ (3 * n + 2) = Q ^ 3 * (Q ^ 3) ^ n := by
        rw [pow_add, ← pow_mul]; ring
      rw [hp1, hp2, hp3]
      ring
  have ht_lhs : Filter.Tendsto (fun N : ℕ => localQPoch Q Q (3 * N))
      Filter.atTop (nhds (qPochInf Q Q)) := by
    refine (tendsto_localQPoch Q Q hQ).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun n hn => by omega⟩
  have ht_rhs : Filter.Tendsto
      (fun N : ℕ => localQPoch Q (Q ^ 3) N * localQPoch (Q ^ 2) (Q ^ 3) N *
        localQPoch (Q ^ 3) (Q ^ 3) N)
      Filter.atTop
      (nhds (qPochInf Q (Q ^ 3) * qPochInf (Q ^ 2) (Q ^ 3) * qPochInf (Q ^ 3) (Q ^ 3))) :=
    ((tendsto_localQPoch Q (Q ^ 3) hQ3).mul (tendsto_localQPoch (Q ^ 2) (Q ^ 3) hQ3)).mul
      (tendsto_localQPoch (Q ^ 3) (Q ^ 3) hQ3)
  simp_rw [hfin] at ht_lhs
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-! ### Step 4: Division-free `ℤ × ℤ` parity decomposition of the quintuple product identity -/

private lemma tsum_prod_mul {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => ‖f p.1 * g p.2‖) ∧
    Summable (fun p : ι × κ => f p.1 * g p.2) ∧
      (∑' x, f x) * (∑' y, g y) = ∑' p : ι × κ, f p.1 * g p.2 := by
  have hnorm : Summable (fun p : ι × κ => ‖f p.1 * g p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfg : Summable (fun p : ι × κ => f p.1 * g p.2) := summable_norm_iff.mp hnorm
  exact ⟨hnorm, hfg, tsum_mul_tsum_of_summable_norm hf.norm hg.norm⟩

private def evenPair (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)
private def oddPair (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2 + 1, p.1 - p.2)

private def eParity : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl p => evenPair p
    | Sum.inr p => oddPair p
  invFun q :=
    if (q.1 + q.2) % 2 = 0 then
      Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
    else
      Sum.inr ((q.1 + q.2 - 1) / 2, (q.1 - q.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨a, b⟩
      dsimp [evenPair]
      have he : (a + b + (a - b)) % 2 = 0 := by omega
      rw [if_pos he]
      congr 1
      ext <;> dsimp <;> omega
    | inr p =>
      rcases p with ⟨a, b⟩
      dsimp [oddPair]
      have ho : (a + b + 1 + (a - b)) % 2 ≠ 0 := by omega
      rw [if_neg ho]
      congr 1
      ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨x, y⟩
    dsimp [evenPair, oddPair]
    by_cases he : (x + y) % 2 = 0
    · rw [if_pos he]; dsimp; ext <;> dsimp <;> omega
    · rw [if_neg he]; dsimp; ext <;> dsimp <;> omega

private lemma tsum_parity_split {F : ℤ × ℤ → ℂ} (hF_norm : Summable (fun q : ℤ × ℤ => ‖F q‖)) :
    Summable (fun p : ℤ × ℤ => F (evenPair p)) ∧
    Summable (fun p : ℤ × ℤ => F (oddPair p)) ∧
    (∑' q : ℤ × ℤ, F q) =
      (∑' p : ℤ × ℤ, F (evenPair p)) + (∑' p : ℤ × ℤ, F (oddPair p)) := by
  let G : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun x => ‖F (eParity x)‖
  have hG : Summable G := (eParity.summable_iff (f := fun q : ℤ × ℤ => ‖F q‖)).mpr hF_norm
  have hinl_norm : Summable (fun p : ℤ × ℤ => ‖F (evenPair p)‖) := by
    have h0 : Summable (G ∘ (@Sum.inl (ℤ × ℤ) (ℤ × ℤ))) :=
      Summable.comp_injective hG Sum.inl_injective
    exact h0.congr (fun _ => rfl)
  have hinr_norm : Summable (fun p : ℤ × ℤ => ‖F (oddPair p)‖) := by
    have h0 : Summable (G ∘ (@Sum.inr (ℤ × ℤ) (ℤ × ℤ))) :=
      Summable.comp_injective hG Sum.inr_injective
    exact h0.congr (fun _ => rfl)
  have hinl : Summable (fun p : ℤ × ℤ => F (evenPair p)) := summable_norm_iff.mp hinl_norm
  have hinr : Summable (fun p : ℤ × ℤ => F (oddPair p)) := summable_norm_iff.mp hinr_norm
  have htsum_eq : (∑' q : ℤ × ℤ, F q) = ∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), (F ∘ eParity) x :=
    (eParity.tsum_eq (f := F)).symm
  rw [htsum_eq, (summable_sum_compl (f := F ∘ eParity) hinl hinr).2]
  exact ⟨hinl, hinr, rfl⟩

private def eCancel : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1, -p.1 + p.2)
  invFun p := (-p.1, -p.1 + p.2)
  left_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring

private def eEvenMatch : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring

private def eOddMatch : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1 + p.2, -p.1 - 1)
  invFun p := (-p.2 - 1, p.1 - p.2 - 1)
  left_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> ring

private def termL (q lam : ℂ) (p : ℤ × ℤ) : ℂ :=
  thetaTerm ((-lam) * q) (-(q ^ 2)) p.1 *
    thetaTerm (-(lam * q ^ 3)) (-((lam * q ^ 3) ^ 2)) p.2

private def termA (q lam : ℂ) (p : ℤ × ℤ) : ℂ :=
  thetaTerm (-q) ((-lam) * (q ^ 2)) p.1 *
    thetaTerm ((-(lam ^ 2)) * (q ^ 3)) ((-lam) * (q ^ 6)) p.2

private def termB (q lam : ℂ) (p : ℤ × ℤ) : ℂ :=
  q * (thetaTerm (-q) ((-lam) * (q ^ 2)) p.1 *
    thetaTerm (-lam) ((-(lam ^ 2)) * (q ^ 9)) p.2)

private lemma sign_prod_eq_of_sum_even {x y : ℤ} (h : (x + y) % 2 = 0) :
    (-1 : ℂ) ^ (triPlus x + triMinus x) * (-1 : ℂ) ^ (triPlus y + triMinus y) = 1 := by
  rw [neg_one_pow_tri_sum x, neg_one_pow_tri_sum y]
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    rw [if_pos hx, if_pos hy]; ring
  · have hy : y % 2 ≠ 0 := by omega
    rw [if_neg hx, if_neg hy]; ring

private lemma sign_prod_eq_of_sum_odd {x y : ℤ} (h : (x + y) % 2 ≠ 0) :
    (-1 : ℂ) ^ (triPlus x + triMinus x) * (-1 : ℂ) ^ (triPlus y + triMinus y) = -1 := by
  rw [neg_one_pow_tri_sum x, neg_one_pow_tri_sum y]
  by_cases hx : x % 2 = 0
  · have hy : y % 2 ≠ 0 := by omega
    rw [if_pos hx, if_neg hy]; ring
  · have hy : y % 2 = 0 := by omega
    rw [if_neg hx, if_pos hy]; ring

private lemma termL_monomial (q lam : ℂ) (u k : ℤ) :
    termL q lam (u, k) =
      ((-1 : ℂ) ^ (triPlus u + triMinus u) * (-1 : ℂ) ^ (triPlus k + triMinus k)) *
        lam ^ (triPlus u + triPlus k + 2 * triMinus k) *
        q ^ (triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k) := by
  dsimp [termL]
  have h1 := thetaTerm_monomial lam q 1 1 0 2 u
  have h2 := thetaTerm_monomial lam q 1 3 2 6 k
  have ha1 : ((-lam) * q) = -(lam ^ 1 * q ^ 1) := by ring
  have hb1 : (-(q ^ 2)) = -(lam ^ 0 * q ^ 2) := by ring
  have ha2 : (-(lam * q ^ 3)) = -(lam ^ 1 * q ^ 3) := by ring
  have hb2 : (-((lam * q ^ 3) ^ 2)) = -(lam ^ 2 * q ^ 6) := by ring
  rw [ha1, hb1, ha2, hb2, h1, h2]
  simp only [one_mul, zero_mul, add_zero]
  calc ((-1 : ℂ) ^ (triPlus u + triMinus u) * lam ^ triPlus u * q ^ (triPlus u + 2 * triMinus u)) *
        ((-1 : ℂ) ^ (triPlus k + triMinus k) * lam ^ (triPlus k + 2 * triMinus k) *
          q ^ (3 * triPlus k + 6 * triMinus k))
      = ((-1 : ℂ) ^ (triPlus u + triMinus u) * (-1 : ℂ) ^ (triPlus k + triMinus k)) *
          (lam ^ triPlus u * lam ^ (triPlus k + 2 * triMinus k)) *
          (q ^ (triPlus u + 2 * triMinus u) * q ^ (3 * triPlus k + 6 * triMinus k)) := by ring
    _ = ((-1 : ℂ) ^ (triPlus u + triMinus u) * (-1 : ℂ) ^ (triPlus k + triMinus k)) *
          lam ^ (triPlus u + triPlus k + 2 * triMinus k) *
          q ^ (triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        · congr 1; apply congrArg; omega
        · rw [← pow_add]; apply congrArg; omega

private lemma termA_monomial (q lam : ℂ) (v m : ℤ) :
    termA q lam (v, m) =
      ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
        lam ^ (triMinus v + 2 * triPlus m + triMinus m) *
        q ^ (triPlus v + 2 * triMinus v + 3 * triPlus m + 6 * triMinus m) := by
  dsimp [termA]
  have h1 := thetaTerm_monomial lam q 0 1 1 2 v
  have h2 := thetaTerm_monomial lam q 2 3 1 6 m
  have ha1 : (-q) = -(lam ^ 0 * q ^ 1) := by ring
  have hb1 : ((-lam) * (q ^ 2)) = -(lam ^ 1 * q ^ 2) := by ring
  have ha2 : ((-(lam ^ 2)) * (q ^ 3)) = -(lam ^ 2 * q ^ 3) := by ring
  have hb2 : ((-lam) * (q ^ 6)) = -(lam ^ 1 * q ^ 6) := by ring
  rw [ha1, hb1, ha2, hb2, h1, h2]
  simp only [one_mul, zero_mul, zero_add]
  calc ((-1 : ℂ) ^ (triPlus v + triMinus v) * lam ^ triMinus v * q ^ (triPlus v + 2 * triMinus v)) *
        ((-1 : ℂ) ^ (triPlus m + triMinus m) * lam ^ (2 * triPlus m + triMinus m) *
          q ^ (3 * triPlus m + 6 * triMinus m))
      = ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
          (lam ^ triMinus v * lam ^ (2 * triPlus m + triMinus m)) *
          (q ^ (triPlus v + 2 * triMinus v) * q ^ (3 * triPlus m + 6 * triMinus m)) := by ring
    _ = ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
          lam ^ (triMinus v + 2 * triPlus m + triMinus m) *
          q ^ (triPlus v + 2 * triMinus v + 3 * triPlus m + 6 * triMinus m) := by
        rw [← pow_add, ← pow_add]
        congr 1
        · congr 1; apply congrArg; omega
        · rw [← pow_add]; apply congrArg; omega

private lemma termB_monomial (q lam : ℂ) (v m : ℤ) :
    termB q lam (v, m) =
      ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
        lam ^ (triMinus v + triPlus m + 2 * triMinus m) *
        q ^ (1 + triPlus v + 2 * triMinus v + 9 * triMinus m) := by
  dsimp [termB]
  have h1 := thetaTerm_monomial lam q 0 1 1 2 v
  have h2 := thetaTerm_monomial lam q 1 0 2 9 m
  have ha1 : (-q) = -(lam ^ 0 * q ^ 1) := by ring
  have hb1 : ((-lam) * (q ^ 2)) = -(lam ^ 1 * q ^ 2) := by ring
  have ha2 : (-lam) = -(lam ^ 1 * q ^ 0) := by ring
  have hb2 : ((-(lam ^ 2)) * (q ^ 9)) = -(lam ^ 2 * q ^ 9) := by ring
  rw [ha1, hb1, ha2, hb2, h1, h2]
  simp only [one_mul, zero_mul, zero_add]
  calc q * (((-1 : ℂ) ^ (triPlus v + triMinus v) * lam ^ triMinus v *
            q ^ (triPlus v + 2 * triMinus v)) *
          ((-1 : ℂ) ^ (triPlus m + triMinus m) * lam ^ (triPlus m + 2 * triMinus m) *
            q ^ (9 * triMinus m)))
      = ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
          (lam ^ triMinus v * lam ^ (triPlus m + 2 * triMinus m)) *
          (q ^ 1 * q ^ (triPlus v + 2 * triMinus v) * q ^ (9 * triMinus m)) := by
        rw [pow_one]; ring
    _ = ((-1 : ℂ) ^ (triPlus v + triMinus v) * (-1 : ℂ) ^ (triPlus m + triMinus m)) *
          lam ^ (triMinus v + triPlus m + 2 * triMinus m) *
          q ^ (1 + triPlus v + 2 * triMinus v + 9 * triMinus m) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        · congr 1; apply congrArg; omega
        · rw [← pow_add]; apply congrArg; omega

private lemma cancel_A_odd_B_even (q lam : ℂ) (p : ℤ × ℤ) :
    termA q lam (oddPair p) + termB q lam (evenPair (eCancel p)) = 0 := by
  rcases p with ⟨a, b⟩
  dsimp [oddPair, evenPair, eCancel]
  set v1 : ℤ := a + b + 1
  set m1 : ℤ := a - b
  set v2 : ℤ := -a + (-a + b)
  set m2 : ℤ := -a - (-a + b)
  rw [termA_monomial q lam v1 m1, termB_monomial q lam v2 m2]
  rw [sign_prod_eq_of_sum_odd (by dsimp [v1, m1]; omega : (v1 + m1) % 2 ≠ 0),
    sign_prod_eq_of_sum_even (by dsimp [v2, m2]; omega : (v2 + m2) % 2 = 0)]
  have hlam_exp : triMinus v1 + 2 * triPlus m1 + triMinus m1 =
      triMinus v2 + triPlus m2 + 2 * triMinus m2 := by
    have hv1m := two_mul_triMinus v1
    have hm1p := two_mul_triPlus m1
    have hm1m := two_mul_triMinus m1
    have hv2m := two_mul_triMinus v2
    have hm2p := two_mul_triPlus m2
    have hm2m := two_mul_triMinus m2
    have hz : (2 : ℤ) * ((triMinus v1 + 2 * triPlus m1 + triMinus m1 : ℕ) : ℤ) =
        (2 : ℤ) * ((triMinus v2 + triPlus m2 + 2 * triMinus m2 : ℕ) : ℤ) := by
      push_cast
      dsimp [v1, m1, v2, m2] at hv1m hm1p hm1m hv2m hm2p hm2m
      linear_combination hv1m + 2 * hm1p + hm1m - hv2m - hm2p - 2 * hm2m
    omega
  have hq_exp : triPlus v1 + 2 * triMinus v1 + 3 * triPlus m1 + 6 * triMinus m1 =
      1 + triPlus v2 + 2 * triMinus v2 + 9 * triMinus m2 := by
    have hv1p := two_mul_triPlus v1
    have hv1m := two_mul_triMinus v1
    have hm1p := two_mul_triPlus m1
    have hm1m := two_mul_triMinus m1
    have hv2p := two_mul_triPlus v2
    have hv2m := two_mul_triMinus v2
    have hm2m := two_mul_triMinus m2
    have hz : (2 : ℤ) *
          ((triPlus v1 + 2 * triMinus v1 + 3 * triPlus m1 + 6 * triMinus m1 : ℕ) : ℤ) =
        (2 : ℤ) * ((1 + triPlus v2 + 2 * triMinus v2 + 9 * triMinus m2 : ℕ) : ℤ) := by
      push_cast
      dsimp [v1, m1, v2, m2] at hv1p hv1m hm1p hm1m hv2p hv2m hm2m
      linear_combination hv1p + 2 * hv1m + 3 * hm1p + 6 * hm1m - hv2p - 2 * hv2m - 9 * hm2m
    omega
  rw [hlam_exp, hq_exp]
  ring

private lemma match_A_even_L_even (q lam : ℂ) (p : ℤ × ℤ) :
    termA q lam (evenPair p) = termL q lam (evenPair (eEvenMatch p)) := by
  rcases p with ⟨a, b⟩
  dsimp [evenPair, eEvenMatch]
  set v : ℤ := a + b
  set m : ℤ := a - b
  set u : ℤ := a - b + -b
  set k : ℤ := a - b - -b
  rw [termA_monomial q lam v m, termL_monomial q lam u k]
  rw [sign_prod_eq_of_sum_even (by dsimp [v, m]; omega : (v + m) % 2 = 0),
    sign_prod_eq_of_sum_even (by dsimp [u, k]; omega : (u + k) % 2 = 0)]
  have hlam_exp : triMinus v + 2 * triPlus m + triMinus m =
      triPlus u + triPlus k + 2 * triMinus k := by
    have hvm := two_mul_triMinus v
    have hmp := two_mul_triPlus m
    have hmm := two_mul_triMinus m
    have hup := two_mul_triPlus u
    have hkp := two_mul_triPlus k
    have hkm := two_mul_triMinus k
    have hz : (2 : ℤ) * ((triMinus v + 2 * triPlus m + triMinus m : ℕ) : ℤ) =
        (2 : ℤ) * ((triPlus u + triPlus k + 2 * triMinus k : ℕ) : ℤ) := by
      push_cast
      dsimp [v, m, u, k] at hvm hmp hmm hup hkp hkm
      linear_combination hvm + 2 * hmp + hmm - hup - hkp - 2 * hkm
    omega
  have hq_exp : triPlus v + 2 * triMinus v + 3 * triPlus m + 6 * triMinus m =
      triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k := by
    have hvp := two_mul_triPlus v
    have hvm := two_mul_triMinus v
    have hmp := two_mul_triPlus m
    have hmm := two_mul_triMinus m
    have hup := two_mul_triPlus u
    have hum := two_mul_triMinus u
    have hkp := two_mul_triPlus k
    have hkm := two_mul_triMinus k
    have hz : (2 : ℤ) * ((triPlus v + 2 * triMinus v + 3 * triPlus m + 6 * triMinus m : ℕ) : ℤ) =
        (2 : ℤ) * ((triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k : ℕ) : ℤ) := by
      push_cast
      dsimp [v, m, u, k] at hvp hvm hmp hmm hup hum hkp hkm
      linear_combination hvp + 2 * hvm + 3 * hmp + 6 * hmm - hup - 2 * hum - 3 * hkp - 6 * hkm
    omega
  rw [hlam_exp, hq_exp]

private lemma match_L_odd_B_odd (q lam : ℂ) (p : ℤ × ℤ) :
    termL q lam (oddPair p) = termB q lam (oddPair (eOddMatch p)) := by
  rcases p with ⟨a, b⟩
  dsimp [oddPair, eOddMatch]
  set u : ℤ := a + b + 1
  set k : ℤ := a - b
  set v : ℤ := -a + b + (-a - 1) + 1
  set m : ℤ := -a + b - (-a - 1)
  rw [termL_monomial q lam u k, termB_monomial q lam v m]
  rw [sign_prod_eq_of_sum_odd (by dsimp [u, k]; omega : (u + k) % 2 ≠ 0),
    sign_prod_eq_of_sum_odd (by dsimp [v, m]; omega : (v + m) % 2 ≠ 0)]
  have hlam_exp : triPlus u + triPlus k + 2 * triMinus k =
      triMinus v + triPlus m + 2 * triMinus m := by
    have hup := two_mul_triPlus u
    have hkp := two_mul_triPlus k
    have hkm := two_mul_triMinus k
    have hvm := two_mul_triMinus v
    have hmp := two_mul_triPlus m
    have hmm := two_mul_triMinus m
    have hz : (2 : ℤ) * ((triPlus u + triPlus k + 2 * triMinus k : ℕ) : ℤ) =
        (2 : ℤ) * ((triMinus v + triPlus m + 2 * triMinus m : ℕ) : ℤ) := by
      push_cast
      dsimp [u, k, v, m] at hup hkp hkm hvm hmp hmm
      linear_combination hup + hkp + 2 * hkm - hvm - hmp - 2 * hmm
    omega
  have hq_exp : triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k =
      1 + triPlus v + 2 * triMinus v + 9 * triMinus m := by
    have hup := two_mul_triPlus u
    have hum := two_mul_triMinus u
    have hkp := two_mul_triPlus k
    have hkm := two_mul_triMinus k
    have hvp := two_mul_triPlus v
    have hvm := two_mul_triMinus v
    have hmm := two_mul_triMinus m
    have hz : (2 : ℤ) * ((triPlus u + 2 * triMinus u + 3 * triPlus k + 6 * triMinus k : ℕ) : ℤ) =
        (2 : ℤ) * ((1 + triPlus v + 2 * triMinus v + 9 * triMinus m : ℕ) : ℤ) := by
      push_cast
      dsimp [u, k, v, m] at hup hum hkp hkm hvp hvm hmm
      linear_combination hup + 2 * hum + 3 * hkp + 6 * hkm - hvp - 2 * hvm - 9 * hmm
    omega
  rw [hlam_exp, hq_exp]

end Entry311Helpers

theorem solution (q lam : ℂ) (hq : ‖q‖ < 1)
    (hlam : ‖lam‖ < 1) :
    ramanujanTheta (-q) (-lam * q ^ 2) ≠ 0 ∧
    (((ramanujanTheta ((-lam) * q) (-(q ^ (2)))) / (ramanujanTheta (-q) ((-lam) * (q ^ (2))))) * (qPochInf (lam * (q ^ (3))) (lam * (q ^ (3))))) =
      ((ramanujanTheta ((-(lam ^ (2))) * (q ^ (3))) ((-lam) * (q ^ (6)))) + (q * (ramanujanTheta (-lam) ((-(lam ^ (2))) * (q ^ (9)))))) := by
  have hpow_lt : ∀ {z : ℂ} (hz : ‖z‖ < 1) {k : ℕ} (_ : 1 ≤ k), ‖z ^ k‖ < 1 := by
    intro z hz k hk
    rw [norm_pow]
    calc ‖z‖ ^ k ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) hz.le hk
      _ = ‖z‖ := pow_one _
      _ < 1 := hz
  have hmul_lt : ∀ {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1), ‖x * y‖ < 1 := by
    intro x y hx hy
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy.le (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ < 1 := hx
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hnq2 : ‖-(q ^ 2)‖ < 1 := by rw [norm_neg]; exact hpow_lt hq (by omega)
  have hnq3 : ‖q ^ 3‖ < 1 := hpow_lt hq (by omega)
  have hnq6 : ‖q ^ 6‖ < 1 := hpow_lt hq (by omega)
  have hnq9 : ‖q ^ 9‖ < 1 := hpow_lt hq (by omega)
  have hnlam : ‖-lam‖ < 1 := by simpa using hlam
  have hnlam2 : ‖lam ^ 2‖ < 1 := hpow_lt hlam (by omega)
  have hn_lam_q : ‖(-lam) * q‖ < 1 := hmul_lt hnlam hq
  have hn_lam_q2 : ‖(-lam) * (q ^ 2)‖ < 1 :=
    hmul_lt hnlam (by simpa [norm_neg] using hnq2)
  have hQ_lt : ‖lam * (q ^ 3)‖ < 1 := hmul_lt hlam hnq3
  have hnQ : ‖-(lam * q ^ 3)‖ < 1 := by simpa using hQ_lt
  have hnQ2 : ‖-((lam * q ^ 3) ^ 2)‖ < 1 := by rw [norm_neg]; exact hpow_lt hQ_lt (by omega)
  have hn_lam2_q3 : ‖(-(lam ^ 2)) * (q ^ 3)‖ < 1 :=
    hmul_lt (by simpa using hnlam2) hnq3
  have hn_lam_q6 : ‖(-lam) * (q ^ 6)‖ < 1 := hmul_lt hnlam hnq6
  have hn_lam2_q9 : ‖(-(lam ^ 2)) * (q ^ 9)‖ < 1 :=
    hmul_lt (by simpa using hnlam2) hnq9
  -- Conjunct 1: `ramanujanTheta (-q) (-lam * q ^ 2) ≠ 0`
  have hden_ne : ramanujanTheta (-q) (-lam * q ^ 2) ≠ 0 := by
    have hjtp := jacobi_triple_product hnq hn_lam_q2
    rw [neg_neg, show -((-lam) * (q ^ 2)) = lam * q ^ 2 by ring,
      show (-q) * ((-lam) * (q ^ 2)) = lam * q ^ 3 by ring] at hjtp
    have heq : ramanujanTheta (-q) (-lam * q ^ 2) =
        ramanujanTheta (-q) ((-lam) * (q ^ 2)) := by ring_nf
    rw [heq, ← hjtp]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact qPochInf_ne_zero_of_lt_one hq hQ_lt
    · exact qPochInf_ne_zero_of_lt_one (by simpa [norm_neg] using hn_lam_q2) hQ_lt
    · exact qPochInf_ne_zero_of_lt_one hQ_lt hQ_lt
  refine ⟨hden_ne, ?_⟩
  -- Conjunct 2: Clear the denominator and invoke Euler's pentagonal identity on `Q = lam * q^3`
  have hden_ne' : ramanujanTheta (-q) ((-lam) * (q ^ 2)) ≠ 0 := by
    convert hden_ne using 2
  rw [div_mul_eq_mul_div, div_eq_iff hden_ne', euler_pentagonal hQ_lt]
  -- Expand all theta functions into summable `ℤ × ℤ` series
  have hs_lu := summable_thetaTerm hn_lam_q hnq2
  have hs_lk := summable_thetaTerm hnQ hnQ2
  have hs_dv := summable_thetaTerm hnq hn_lam_q2
  have hs_am := summable_thetaTerm hn_lam2_q3 hn_lam_q6
  have hs_bm := summable_thetaTerm hnlam hn_lam2_q9
  obtain ⟨hsL_norm, _, hprodL⟩ := tsum_prod_mul hs_lu hs_lk
  obtain ⟨hsA_norm, _, hprodA⟩ := tsum_prod_mul hs_dv hs_am
  obtain ⟨hsB0_norm, _, hprodB0⟩ := tsum_prod_mul hs_dv hs_bm
  have hsL_norm' : Summable (fun p : ℤ × ℤ => ‖termL q lam p‖) := hsL_norm
  have hsA_norm' : Summable (fun p : ℤ × ℤ => ‖termA q lam p‖) := hsA_norm
  have hsB_norm' : Summable (fun p : ℤ × ℤ => ‖termB q lam p‖) := by
    have hmul := hsB0_norm.mul_left ‖q‖
    exact hmul.congr (fun p => by dsimp [termB]; rw [← norm_mul])
  have hL_eq : ramanujanTheta ((-lam) * q) (-(q ^ 2)) *
      ramanujanTheta (-(lam * (q ^ 3))) (-((lam * (q ^ 3)) ^ 2)) =
        ∑' p : ℤ × ℤ, termL q lam p := hprodL
  have hR_eq : (ramanujanTheta ((-(lam ^ 2)) * (q ^ 3)) ((-lam) * (q ^ 6)) +
        q * ramanujanTheta (-lam) ((-(lam ^ 2)) * (q ^ 9))) *
      ramanujanTheta (-q) ((-lam) * (q ^ 2)) =
        (∑' p : ℤ × ℤ, termA q lam p) + (∑' p : ℤ × ℤ, termB q lam p) := by
    calc (ramanujanTheta ((-(lam ^ 2)) * (q ^ 3)) ((-lam) * (q ^ 6)) +
            q * ramanujanTheta (-lam) ((-(lam ^ 2)) * (q ^ 9))) *
          ramanujanTheta (-q) ((-lam) * (q ^ 2))
        = (ramanujanTheta (-q) ((-lam) * (q ^ 2)) *
            ramanujanTheta ((-(lam ^ 2)) * (q ^ 3)) ((-lam) * (q ^ 6))) +
          q * (ramanujanTheta (-q) ((-lam) * (q ^ 2)) *
            ramanujanTheta (-lam) ((-(lam ^ 2)) * (q ^ 9))) := by ring
      _ = (∑' p : ℤ × ℤ, termA q lam p) +
            q * (∑' p : ℤ × ℤ, thetaTerm (-q) ((-lam) * (q ^ 2)) p.1 *
              thetaTerm (-lam) ((-(lam ^ 2)) * (q ^ 9)) p.2) := by
          simp only [ramanujanTheta_eq_tsum]
          rw [hprodA, hprodB0]
          rfl
      _ = (∑' p : ℤ × ℤ, termA q lam p) + (∑' p : ℤ × ℤ, termB q lam p) := by
          rw [← tsum_mul_left]
          rfl
  rw [hL_eq, hR_eq]
  obtain ⟨_, _, hsplitL⟩ := tsum_parity_split (F := termL q lam) hsL_norm'
  obtain ⟨_, hsA_odd, hsplitA⟩ := tsum_parity_split (F := termA q lam) hsA_norm'
  obtain ⟨hsB_even, _, hsplitB⟩ := tsum_parity_split (F := termB q lam) hsB_norm'
  rw [hsplitL, hsplitA, hsplitB]
  -- 1. Even match: `∑' p, termA (evenPair p) = ∑' p, termL (evenPair p)`
  have h_even_eq : (∑' p : ℤ × ℤ, termA q lam (evenPair p)) =
      ∑' p : ℤ × ℤ, termL q lam (evenPair p) := by
    simp_rw [match_A_even_L_even q lam]
    exact eEvenMatch.tsum_eq (f := fun p : ℤ × ℤ => termL q lam (evenPair p))
  -- 2. Odd match: `∑' p, termL (oddPair p) = ∑' p, termB (oddPair p)`
  have h_odd_eq : (∑' p : ℤ × ℤ, termL q lam (oddPair p)) =
      ∑' p : ℤ × ℤ, termB q lam (oddPair p) := by
    simp_rw [match_L_odd_B_odd q lam]
    exact eOddMatch.tsum_eq (f := fun p : ℤ × ℤ => termB q lam (oddPair p))
  -- 3. Cancellation: `(∑' p, termA (oddPair p)) + (∑' p, termB (evenPair p)) = 0`
  have h_cancel : (∑' p : ℤ × ℤ, termA q lam (oddPair p)) +
      (∑' p : ℤ × ℤ, termB q lam (evenPair p)) = 0 := by
    have hre : (∑' p : ℤ × ℤ, termB q lam (evenPair (eCancel p))) =
        ∑' p : ℤ × ℤ, termB q lam (evenPair p) :=
      eCancel.tsum_eq (f := fun p : ℤ × ℤ => termB q lam (evenPair p))
    rw [← hre]
    have hsB_ec : Summable (fun p : ℤ × ℤ => termB q lam (evenPair (eCancel p))) :=
      (eCancel.summable_iff (f := fun p : ℤ × ℤ => termB q lam (evenPair p))).mpr hsB_even
    rw [← hsA_odd.tsum_add hsB_ec]
    simp_rw [cancel_A_odd_B_even q lam]
    exact tsum_zero
  linear_combination -h_even_eq + h_odd_eq - h_cancel
