-- Prove2me | solution 1 for Gaps246.prime_grid_error_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T08:03:10.931904+00:00
-- url     : https://prove2.me/submissions/c045caf1-6ce8-406c-8455-608803b04eb8

import Theorems.hex_1a.hex_55.Thm_Gaps246_retained_kernel_error_tendsto_zero
import Theorems.hex_5d.hex_7d.Thm_Gaps246_agreement_grid_identity
import Theorems.hex_1e.hex_62.Thm_Gaps246_squarefree_grid_loss
import Theorems.hex_95.hex_e0.Thm_Gaps246_prime_grid_cumulative
import Mathlib
import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
/- Simplex compactness adapted from Axiom Math, PrimeGapsLib (Apache 2.0). -/
namespace EuclideanSpace
open scoped PrimeGaps
open Metric
theorem scaledStdSimplex_subset_closedBall {k : ℕ} {s : ℝ} :
    𝓡(k, s) ⊆ closedBall 0 s := fun x hx ↦ by
  simp_rw [mem_closedBall_zero_iff, norm_eq, Real.norm_eq_abs, abs_of_nonneg (hx.1 _)]
  grw [sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx.1 i]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (sum_nonneg fun i _ ↦ hx.1 i)] using hx.2

theorem isClosed_scaledStdSimplex {k : ℕ} {s : ℝ} : IsClosed (𝓡(k, s)) := by
  rw [scaledStdSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun _ ↦ isClosed_le ?_ ?_) <| isClosed_le ?_ ?_ <;> fun_prop

theorem isCompact_scaledStdSimplex {k : ℕ} {s : ℝ} : IsCompact (𝓡(k, s)) :=
  isCompact_of_isClosed_isBounded isClosed_scaledStdSimplex <|
    isBounded_closedBall.subset scaledStdSimplex_subset_closedBall

end EuclideanSpace
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
theorem solution
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    : Tendsto (fun N : ℕ =>
        (primeForm 50 N δ θ ε F - gridPrime 50 N δ θ ε F) / gridScale N δ θ ^ 51)
        atTop (𝓝 0) := by
  classical
  let I := fun (m : Fin 50) (p : ℝ) (x y : Option (Fin 50)) =>
    if stripM m x = stripM m y then
      if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
    else 0
  have first : Tendsto (fun N : ℕ => (primeForm 50 N δ θ ε F -
      profileForm 50 N δ θ ε F I) / gridScale N δ θ ^ 51) atTop (𝓝 0) :=
    Gaps246.retained_kernel_error_tendsto_zero ε θ he he1 ht hh hr F hf hs δ hd
  suffices last : Tendsto (fun N : ℕ => (profileForm 50 N δ θ ε F I -
      gridPrime 50 N δ θ ε F) / gridScale N δ θ ^ 51) atTop (𝓝 0) by
    simpa only [← add_div,sub_add_sub_cancel,zero_add] using first.add last
  have hc : IsCompact (enlargedSimplex 50 ε) := EuclideanSpace.isCompact_scaledStdSimplex
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' : ∀ x, |F x| ≤ |M| := by
    intro x
    by_cases hz : F x = 0
    · simp [hz]
    · simpa only [Real.norm_eq_abs] using (hM x (hs hz)).trans (le_abs_self _)
  have hlim : Tendsto (fun n : ℕ => D₀ n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      Real.tendsto_log_atTop)).comp tendsto_natCast_atTop_atTop
  let S := fun N => ∑ a ∈ gridAxis N δ θ ε, 1 / (a.totient:ℝ)
  let g := fun N => gridScale N δ θ
  have ha : Tendsto (fun N => S N / g N) atTop (𝓝 (1+ε)) :=
    Gaps246.prime_grid_cumulative δ θ (1+ε) (sub_pos.mpr hd.2) (by linarith)
  have hz : Tendsto (fun N : ℕ => 4 / D₀ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  have htop : Tendsto (fun N : ℕ => (50:ℝ)*((|M|^2*51^2)*|S N / g N|^51)*(4 / D₀ N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (50:ℝ))).mul
        ((tendsto_const_nhds (x := (|M|^2*51^2))).mul (ha.abs.pow 51))).mul hz
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ htop
  filter_upwards [hlim.eventually_ge_atTop 4,(eventually_gt_atTop (1:ℝ)).natCast_atTop] with N hn hn1
  let d := D₀ (N:ℝ)
  let q := ⌊d⌋₊
  let X := ⌊radius N δ θ ^ (1+ε)⌋₊
  have hd' : 4 ≤ d := hn
  have hd0 : 0 < d := by linarith
  have hq : 2 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq0 : 0 < (q:ℝ) := by positivity
  have hq' : d ≤ 2*(q:ℝ) := by
    have hlt : d < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let A := gridAxis N δ θ ε
  let G := Fintype.piFinset (fun _ : Fin 50 => A)
  let D := PG246Weights.domain 50 N δ θ ε
  let R := radius N δ θ
  let f := profileVal N δ θ F
  have hR : 1 < R := by
    exact Real.one_lt_rpow hn1 (sub_pos.mpr hd.2)
  have memD (r) (hg : r ∈ G) (hnz : f r ≠ 0) (hsq : Squarefree (∏ i, r i)) :
      r ∈ D := by
    have hm (i) := mem_filter.mp (Fintype.mem_piFinset.mp hg i)
    have hpos (i) : (0:ℝ) < r i := Nat.cast_pos.mpr (mem_Icc.mp (hm i).1).1
    have hb : (∏ i, r i) ≤ X := by
      have hc : (∑ i, Real.log (r i) / Real.log R) ≤ 1+ε :=
        (hs (show WithLp.toLp 2 (fun i => Real.log (r i) / Real.log R) ∈ Function.support F from hnz)).2
      apply Nat.le_floor
      rw [Nat.cast_prod,← Real.log_le_log_iff (prod_pos (fun i _ => hpos i))
        (Real.rpow_pos_of_pos (lt_trans zero_lt_one hR) _),
        Real.log_prod (fun i _ => (hpos i).ne'),Real.log_rpow (lt_trans zero_lt_one hR)]
      rwa [← sum_div,div_le_iff₀ (Real.log_pos hR)] at hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hm i).1),hb⟩,
      Nat.Coprime.prod_left (fun i _ => (hm i).2),hsq⟩
  let H := fun (r : Fin 50 → ℕ) (a : ℕ) => (a.totient:ℝ) * ∏ i, ((r i).totient:ℝ)
  let loss := fun r a => if Squarefree (a * ∏ i, r i) then (0:ℝ) else 1/H r a
  let U := fun (m : Fin 50) (r : Fin 50 → ℕ) a => Function.update r m a
  let Y := fun m r a => f r * f (U m r a) / H r a
  let J := fun m r a => if r ∈ D ∧ U m r a ∈ D then Y m r a else 0
  have lp (r a) : 0 ≤ loss r a := by unfold loss H; split <;> positivity
  have point (m r) (hr' : r ∈ G) (a) (ha' : a ∈ A) :
      |J m r a - Y m r a| ≤ |M|^2 * loss r a := by
    unfold J
    split
    · rw [sub_self,abs_zero]; exact mul_nonneg (sq_nonneg _) (lp r a)
    rename_i hnD
    rw [zero_sub,abs_neg]
    by_cases hz' : f r = 0 ∨ f (U m r a) = 0
    · have hY : Y m r a = 0 := by unfold Y; rw [mul_eq_zero.mpr hz',zero_div]
      rw [hY,abs_zero]; exact mul_nonneg (sq_nonneg _) (lp r a)
    have hbad : ¬Squarefree (a * ∏ i, r i) := by
      intro hsq
      apply hnD
      have hr0 := not_or.mp hz'
      refine ⟨memD r hr' hr0.1 (hsq.squarefree_of_dvd (dvd_mul_left _ _)),
        memD (U m r a) ?_ hr0.2 (hsq.squarefree_of_dvd ?_)⟩
      · refine Fintype.mem_piFinset.mpr fun i => ?_
        by_cases e : i = m
        · subst i; simpa [U] using ha'
        · simpa [U,e] using Fintype.mem_piFinset.mp hr' i
      · rw [← mul_prod_erase _ (U m r a) (mem_univ m)]
        have hprod : (∏ i ∈ univ.erase m, U m r a i) = ∏ i ∈ univ.erase m, r i :=
          prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
        rw [hprod,show U m r a m = a by simp [U]]
        exact mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ (erase_subset m univ))
    have hH : 0 ≤ H r a := by unfold H; positivity
    unfold Y loss
    rw [if_neg hbad,abs_div,abs_of_nonneg hH,abs_mul,← mul_div_assoc,mul_one,sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hM' _) (hM' _) (abs_nonneg _) (abs_nonneg _)) hH
  let T := fun m : Fin 50 => G.filter (fun r => (∏ i ∈ univ.erase m, (r i:ℝ)) ≤ R^(1-ε))
  have axis : (∑ r ∈ G, ∑ a ∈ A, loss r a) ≤ S N^51 * 51^2 * (4/d) := by
    have b := Gaps246.squarefree_grid_loss 50 X q hq
    dsimp only at b
    have hs' : 0 ≤ S N := sum_nonneg fun _ _ => by positivity
    refine le_trans b ?_
    change S N^(50+1) * (((50:ℕ):ℝ)+1)^2 * (2/(q:ℝ)) ≤ _
    norm_num
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hq0 hd0]
    linarith
  have main : |profileForm 50 N δ θ ε F I - gridPrime 50 N δ θ ε F| ≤
      50 * (|M|^2 * (S N^51 * 51^2 * (4/d))) := by
    have ag := Gaps246.agreement_grid_identity 50 N δ θ ε F
    dsimp only at ag
    rw [show profileForm 50 N δ θ ε F I =
      ∑ m, ∑ r ∈ T m, ∑ a ∈ A, J m r a from ag]
    change |(∑ m, ∑ r ∈ T m, ∑ a ∈ A, J m r a) -
      (∑ m, ∑ r ∈ T m, ∑ a ∈ A, Y m r a)| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each (m) : |(∑ r ∈ T m, ∑ a ∈ A, J m r a) -
        (∑ r ∈ T m, ∑ a ∈ A, Y m r a)| ≤ |M|^2 * (S N^51 * 51^2 * (4/d)) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left axis (sq_nonneg |M|))
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show T m ⊆ G from filter_subset _ _)
        (fun r _ _ => mul_nonneg (sq_nonneg |M|) (sum_nonneg fun a _ => lp r a)))
      refine sum_le_sum fun r hr' => ?_
      rw [← sum_sub_distrib,mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (point m r (mem_filter.mp hr').1))
    exact (sum_le_sum (fun m _ => each m)).trans_eq (by simp [nsmul_eq_mul])
  have hS : 0 ≤ S N := sum_nonneg fun _ _ => by positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_pow]
  refine (div_le_div_of_nonneg_right main (by positivity)).trans_eq ?_
  rw [abs_div,abs_of_nonneg hS,div_pow]
  unfold g
  change _ = 50 * (|M|^2*51^2*(S N^51/|gridScale N δ θ|^51))*(4/d)
  ring
