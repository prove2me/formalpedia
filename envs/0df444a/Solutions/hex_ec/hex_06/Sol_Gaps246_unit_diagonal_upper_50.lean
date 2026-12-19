-- Prove2me | solution 1 for Gaps246.unit_diagonal_upper_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:14:51.685811+00:00
-- url     : https://prove2.me/submissions/a0e22f2e-4977-4945-b164-a00f10eaf490

import Theorems.hex_fa.hex_ff.Thm_Gaps246_disjoint_box_quadrature
import Theorems.hex_a4.hex_ce.Thm_Gaps246_primorial_reciprocal_totient_discrepancy
import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open scoped PrimeGaps
open Filter
set_option maxHeartbeats 1300000 in
theorem solution (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (G : EuclideanSpace ℝ (Fin 50) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 50) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.diagonalMass 50 N 0 (2*b) 0 G ≤
        PG246Weights.scale 50 N 0 (2*b) * (∫ x in 𝓡 50, (G x) ^ 2) +
        A * PG246Weights.scale 50 N 0 (2*b) / D₀ (N : ℝ) := by
  classical
  obtain ⟨C,hC,hbox⟩ := Gaps246.disjoint_box_quadrature G hg hs
  have hb0 := hb.1
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  have hpoly : ∀ᶠ N : ℕ in atTop, (Real.log (Real.log N))^5 ≤ b * Real.log N := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero
    simp only [one_mul,add_zero] at h
    have he := ((h.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds hb0)).natCast_atTop
    filter_upwards [he,(eventually_gt_atTop (1:ℝ)).natCast_atTop] with n hn hn1
    exact ((div_lt_iff₀ (Real.log_pos hn1)).mp hn).le
  let I := ∫ x in 𝓡 50, (G x)^2
  suffices ev : ∀ᶠ N : ℕ in atTop, PG246Weights.diagonalMass 50 N 0 (2*b) 0 G ≤
      PG246Weights.scale 50 N 0 (2*b) * I +
      (C*25) * PG246Weights.scale 50 N 0 (2*b) / D₀ N by
    obtain ⟨T,ht⟩ := eventually_atTop.mp ev
    exact ⟨C*25,T,fun N hN => ht N (by exact_mod_cast hN)⟩
  filter_upwards [hlim.eventually_ge_atTop 25,hpoly,lem_W_size,
    (eventually_gt_atTop (1:ℝ)).natCast_atTop,
    (Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))).natCast_atTop]
    with N hd hpol hw hn hll
  let d := D₀ (N:ℝ)
  let q := ⌊d⌋₊
  let m := W N
  let R := PG246Weights.radius N 0 (2*b)
  let L := Real.log R
  let S := (m.totient:ℝ) / m * L
  let E := 25 / d
  have hd25 : 25 ≤ d := hd
  have hd0 : 0 < d := by linarith
  have hq : 2 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq' : d ≤ 2*(q:ℝ) := by
    have hlt : d < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hq0 : 0 < (q:ℝ) := by linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from PrimeGaps.W_pos)
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have ht : (1:ℝ) ≤ m.totient := PrimeGaps.one_le_totient_W
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hr : L = b * Real.log N := by
    unfold L R PG246Weights.radius
    rw [Real.log_rpow (lt_trans zero_lt_one hn)]
    ring
  have hL : 0 < L := hr.symm ▸ mul_pos hb0 (Real.log_pos hn)
  have hR : 0 < R := by unfold R PG246Weights.radius; positivity
  have hS : 0 < S := by unfold S; positivity
  have hmS : (m:ℝ)*d ≤ S := by
    have hdll : d ≤ Real.log (Real.log N) :=
      (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hll)).trans (by linarith)
    have h1 : (m:ℝ)^2 * d ≤ L := by
      rw [hr]
      refine le_trans ?_ hpol
      calc
        _ ≤ ((Real.log (Real.log N))^2)^2 * Real.log (Real.log N) :=
          mul_le_mul (pow_le_pow_left₀ hm0.le hw 2) hdll hd0.le (by positivity)
        _ = _ := by ring
    unfold S
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    exact (by ring : (m:ℝ)*d*m = (m:ℝ)^2*d).le.trans (h1.trans (le_mul_of_one_le_left hL.le ht))
  let D := PG246Weights.domain 50 N 0 (2*b) 0
  let A := fun X : ℕ => ∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n.totient : ℝ)
  let u := fun n => A n / S
  let l := fun n : ℕ => u (n-1)
  let t := fun n : ℕ => Real.log n / L
  have mono : Monotone u := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ hS.le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hij)) (fun _ _ _ => by positivity)
  have ord (i j : ℕ) (h : i < j) : u i ≤ l j := mono (by omega : i ≤ j-1)
  have props (r) (hmem : r ∈ D) (i) : 1 ≤ r i ∧ (r i : ℝ) ≤ R ∧ (r i).Coprime m := by
    unfold D PG246Weights.domain PG246Weights.tuples at hmem
    obtain ⟨hmem,hcop,_⟩ := mem_filter.mp hmem
    have hj := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hmem).1 i)
    rw [add_zero,Real.rpow_one] at hj
    exact ⟨hj.1,(Nat.cast_le.mpr hj.2).trans (Nat.floor_le hR.le),
      hcop.coprime_dvd_left (dvd_prod_of_mem r (mem_univ i))⟩
  have width (n : ℕ) (hn1 : 1 ≤ n) (hc : n.Coprime m) :
      u n - l n = 1 / ((n.totient:ℝ)*S) := by
    have ha : A n = A (n-1) + 1 / (n.totient:ℝ) := by
      cases n with
      | zero => omega
      | succ j =>
        unfold A
        rw [sum_filter,sum_filter,sum_Icc_succ_top (by omega),if_pos hc,Nat.succ_sub_one]
    unfold l u
    rw [ha]
    ring
  have hE : 0 ≤ E := by unfold E; positivity
  have boxes (r) (hmem : r ∈ D) (i) :
      0 ≤ l (r i) ∧ l (r i) ≤ u (r i) ∧ u (r i) ≤ 2 ∧
        0 ≤ t (r i) ∧ t (r i) ≤ 2 ∧ t (r i) - E ≤ l (r i) ∧ u (r i) ≤ t (r i) + E := by
    obtain ⟨hn1,hnR,hcop⟩ := props r hmem i
    generalize r i = n at hn1 hnR hcop ⊢
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
    have ht1 : t n ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hn0 hnR)
    have ht2 : 0 ≤ t n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hL.le
    have hV : (m.totient:ℝ) / m * Real.log n = S * t n := by
      unfold S t
      field_simp
    have herr : |A n - S * t n| ≤ 2 * (S * t n) / q + 20 * (m:ℝ) := by
      rw [← hV]
      exact Gaps246.primorial_reciprocal_totient_discrepancy q n hq hn1
    have htop : |u n - t n| ≤ 24 / d := by
      unfold u
      rw [div_sub' hS.ne',abs_div,abs_of_pos hS, div_le_iff₀ hS]
      refine herr.trans ?_
      have hfirst : 2 * (S * t n) / q ≤ 4 / d * S := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hq0 hd0]
        nlinarith [mul_le_mul_of_nonneg_left hq' hS.le,
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hS.le ht1) hd0.le]
      have hsecond : 20 * (m:ℝ) ≤ 20 / d * S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0]; nlinarith
      exact (add_le_add hfirst hsecond).trans_eq (by ring)
    have hwid : u n - l n ≤ 1 / d := by
      rw [width n hn1 hcop]
      have hphi : (1:ℝ) ≤ n.totient := by exact_mod_cast (Nat.totient_pos.mpr hn1)
      exact one_div_le_one_div_of_le hd0 (((le_mul_of_one_le_left hd0.le hm).trans hmS).trans
        (le_mul_of_one_le_left hS.le hphi))
    have hsum : 24 / d + 1 / d = E := by unfold E; ring
    have hsmall : E ≤ 1 := (div_le_one hd0).mpr hd25
    rw [abs_le] at htop
    refine ⟨by unfold l u A; positivity,mono (Nat.sub_le n 1),?_,ht2,?_,?_,?_⟩ <;>
      linarith only [htop.1,htop.2,ht1,hwid,hsum,hsmall,show 0 ≤ 1 / d by positivity]
  have hbound := hbox D l u t E hE ord boxes
  let sc := PG246Weights.scale 50 N 0 (2*b)
  have heq : sc = (N:ℝ) / m * S^50 := by
    change (m.totient:ℝ)^50 * N * L^50 / (m:ℝ)^(50+1) = _
    unfold S
    rw [mul_pow,div_pow]
    ring
  have sc0 : 0 ≤ sc := by rw [heq]; positivity
  calc
    _ = sc * (∑ r ∈ D, G (WithLp.toLp 2 (fun i => t (r i))) ^ 2 *
        ∏ i, (u (r i) - l (r i))) := by
      unfold PG246Weights.diagonalMass
      rw [heq, mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun r hmem => ?_
      have hw : (∏ i, (u (r i) - l (r i))) =
          1 / ((∏ i, ((r i).totient:ℝ)) * S^50) := by
        rw [prod_congr rfl (fun i _ => width (r i) (props r hmem i).1 (props r hmem i).2.2)]
        rw [prod_div_distrib,prod_const_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      rw [hw]
      change G (WithLp.toLp 2 (fun i => t (r i))) ^ 2 / _ = _
      have hφ : 0 < ∏ i, ((r i).totient:ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (props r hmem i).1)
      field_simp
    _ ≤ sc * (I + C * E) := mul_le_mul_of_nonneg_left hbound sc0
    _ = sc * I + C * 25 * sc / d := by unfold E; ring
