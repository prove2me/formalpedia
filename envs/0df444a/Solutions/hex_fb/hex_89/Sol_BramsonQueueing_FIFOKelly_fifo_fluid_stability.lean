-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.fifo_fluid_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:59:47.994864+00:00
-- url     : https://prove2.me/submissions/71e44e5c-b91a-4cfe-b501-6101045c5630

import Theorems.hex_8a.hex_30.Thm_BramsonQueueing_FIFOKelly_emptying_time_bound
import Definitions.hex_27.hex_13.Def_BramsonQueueing_FIFOKelly_Fluid

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

namespace BQ4_FS

variable {K J : ℕ}

lemma powP_nonneg (p : Parameters K J) (n : ℕ) (i j : Fin K) : 0 ≤ (p.data.P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _) (p.data.P_nonneg _ _)

noncomputable def tot (p : Parameters K J) (n : ℕ) : ℝ := ∑ i, ∑ j, (p.data.P ^ n) i j

lemma tot_nonneg (p : Parameters K J) (n : ℕ) : 0 ≤ tot p n :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => powP_nonneg p n i j

lemma row_le_tot (p : Parameters K J) (n : ℕ) (i : Fin K) :
    ∑ j, (p.data.P ^ n) i j ≤ tot p n := by
  unfold tot
  exact Finset.single_le_sum (f := fun i' => ∑ j, (p.data.P ^ n) i' j)
    (fun i' _ => Finset.sum_nonneg fun j _ => powP_nonneg p n i' j) (Finset.mem_univ i)

lemma entry_le_tot (p : Parameters K J) (n : ℕ) (i j : Fin K) :
    (p.data.P ^ n) i j ≤ tot p n :=
  le_trans (Finset.single_le_sum (fun j' _ => powP_nonneg p n i j') (Finset.mem_univ j))
    (row_le_tot p n i)

lemma tot_mul (p : Parameters K J) (n m : ℕ) : tot p (n + m) ≤ tot p n * tot p m := by
  unfold tot
  have h : ∀ i j, (p.data.P ^ (n + m)) i j = ∑ l, (p.data.P ^ n) i l * (p.data.P ^ m) l j := by
    intro i j; rw [pow_add, Matrix.mul_apply]
  simp_rw [h]
  calc ∑ i, ∑ j, ∑ l, (p.data.P ^ n) i l * (p.data.P ^ m) l j
      = ∑ i, ∑ l, (p.data.P ^ n) i l * ∑ j, (p.data.P ^ m) l j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ l, (p.data.P ^ n) i l * tot p m := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_left (row_le_tot p m l) (powP_nonneg p n i l)
    _ = (∑ i, ∑ l, (p.data.P ^ n) i l) * tot p m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

lemma tot_tendsto (p : Parameters K J) : Tendsto (tot p) atTop (nhds 0) := by
  have h : Tendsto (fun n => ∑ i, ∑ j, (p.data.P ^ n) i j) atTop
      (nhds (∑ i : Fin K, ∑ j : Fin K, (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => p.data.P_transient i j
  have e : tot p = fun n => ∑ i, ∑ j, (p.data.P ^ n) i j := rfl
  rw [e]; simpa using h

lemma tot_summable (p : Parameters K J) : Summable (tot p) := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 ((tot_tendsto p).eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num)))) 
  set N' := N + 1 with hN'
  have hN1 : tot p N' ≤ 1/2 := le_of_lt (hN N' (by omega))
  have hpow : ∀ a r, tot p (a * N' + r) ≤ (1/2) ^ a * tot p r := by
    intro a r
    induction a with
    | zero => simp
    | succ a ih =>
      have : (a + 1) * N' + r = N' + (a * N' + r) := by ring
      rw [this]
      calc tot p (N' + (a * N' + r)) ≤ tot p N' * tot p (a * N' + r) := tot_mul p _ _
        _ ≤ (1/2) * ((1/2) ^ a * tot p r) :=
            mul_le_mul hN1 ih (tot_nonneg _ _) (by norm_num)
        _ = (1/2) ^ (a + 1) * tot p r := by ring
  set S := ∑ r ∈ Finset.range N', tot p r
  have hblock : ∀ q, ∑ n ∈ Finset.range (q * N'), tot p n ≤
      ∑ a ∈ Finset.range q, (1/2 : ℝ) ^ a * S := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ (fun a => (1/2:ℝ)^a * S) q,
        show (q + 1) * N' = q * N' + N' by ring, Finset.sum_range_add]
      refine add_le_add ih ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => by
        have := hpow q r
        rwa [show q * N' + r = q * N' + r from rfl] at this
  refine summable_of_sum_range_le (c := 2 * S) (tot_nonneg p) fun n => ?_
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => tot_nonneg p r
  calc ∑ i ∈ Finset.range n, tot p i ≤ ∑ i ∈ Finset.range (n * N'), tot p i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by nlinarith)
        · intro i _ _; exact tot_nonneg p i
    _ ≤ ∑ a ∈ Finset.range n, (1/2 : ℝ) ^ a * S := hblock n
    _ = (∑ a ∈ Finset.range n, (1/2 : ℝ) ^ a) * S := by rw [Finset.sum_mul]
    _ ≤ 2 * S := mul_le_mul_of_nonneg_right (sum_geometric_two_le n) hS

lemma entry_summable (p : Parameters K J) (i j : Fin K) :
    Summable (fun n => (p.data.P ^ n) i j) :=
  Summable.of_nonneg_of_le (fun n => powP_nonneg p n i j) (fun n => entry_le_tot p n i j)
    (tot_summable p)

noncomputable def G (p : Parameters K J) (k l : Fin K) : ℝ := ∑' n, (p.data.P ^ n) k l

lemma G_nonneg (p : Parameters K J) (k l : Fin K) : 0 ≤ G p k l :=
  tsum_nonneg fun n => powP_nonneg p n k l

lemma G_rec (p : Parameters K J) (k l : Fin K) :
    G p k l = (if k = l then 1 else 0) + ∑ i, p.data.P k i * G p i l := by
  unfold G
  rw [(entry_summable p k l).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  · have h : ∀ n, (p.data.P ^ (n + 1)) k l = ∑ i, p.data.P k i * (p.data.P ^ n) i l := by
      intro n; rw [pow_succ', Matrix.mul_apply]
    simp_rw [h]
    rw [Summable.tsum_finsetSum (fun i _ => (entry_summable p i l).mul_left _)]
    exact Finset.sum_congr rfl fun i _ => tsum_mul_left

lemma fundamental_eq (p : Parameters K J) (k l : Fin K) : fundamental p k l = G p l k := by
  unfold fundamental G
  congr 1; ext n
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

lemma G_rec' (p : Parameters K J) (k l : Fin K) :
    G p k l = (if k = l then 1 else 0) + ∑ i, G p k i * p.data.P i l := by
  unfold G
  rw [(entry_summable p k l).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  have h : ∀ n, (p.data.P ^ (n + 1)) k l = ∑ i, (p.data.P ^ n) k i * p.data.P i l := by
    intro n; rw [pow_succ, Matrix.mul_apply]
  simp_rw [h]
  rw [Summable.tsum_finsetSum (fun i _ => (entry_summable p k i).mul_right _)]
  exact Finset.sum_congr rfl fun i _ => tsum_mul_right

lemma lam_eq (p : Parameters K J) (k : Fin K) :
    arrivalRate p k = ∑ l, G p l k * p.data.lam l := by
  unfold arrivalRate; simp_rw [fundamental_eq]

lemma traffic (p : Parameters K J) (k : Fin K) :
    arrivalRate p k = p.data.lam k + ∑ l, p.data.P l k * arrivalRate p l := by
  simp_rw [lam_eq]
  conv_lhs => arg 2; ext l; rw [G_rec']
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma lam_nonneg (p : Parameters K J) (k : Fin K) : 0 ≤ arrivalRate p k := by
  rw [lam_eq]; exact Finset.sum_nonneg fun l _ => mul_nonneg (G_nonneg _ _ _) (p.data.lam_nonneg l)

lemma Plam_nonneg (p : Parameters K J) (k : Fin K) : 0 ≤ ∑ l, p.data.P l k * arrivalRate p l :=
  Finset.sum_nonneg fun l _ => mul_nonneg (p.data.P_nonneg _ _) (lam_nonneg p l)

lemma alpha_le_lam (p : Parameters K J) (k : Fin K) : p.data.lam k ≤ arrivalRate p k := by
  have := traffic p k; have := Plam_nonneg p k; linarith

lemma zero_rate (p : Parameters K J) (k : Fin K) (h : ¬ 0 < arrivalRate p k) :
    p.data.lam k = 0 ∧ ∀ l, p.data.P l k * arrivalRate p l = 0 := by
  have h0 : arrivalRate p k = 0 := le_antisymm (not_lt.1 h) (lam_nonneg p k)
  have ht := traffic p k
  have h1 := p.data.lam_nonneg k
  have h2 := Plam_nonneg p k
  have hs : ∑ l, p.data.P l k * arrivalRate p l = 0 := by linarith
  refine ⟨by linarith, fun l => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (p.data.P_nonneg _ _)
    (lam_nonneg p l))).1 hs l (Finset.mem_univ _)

lemma noroute (p : Parameters K J) (k l : Fin K) (hk : ¬ 0 < arrivalRate p k)
    (hl : 0 < arrivalRate p l) : p.data.P l k = 0 := by
  have := (zero_rate p k hk).2 l
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

noncomputable def om (p : Parameters K J) (l : Fin K) : ℝ := ∑ i, G p l i * p.data.m i

lemma om_rec (p : Parameters K J) (l : Fin K) :
    om p l = p.data.m l + ∑ k, p.data.P l k * om p k := by
  unfold om
  conv_lhs => arg 2; ext i; rw [G_rec]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma om_nonneg (p : Parameters K J) (l : Fin K) : 0 ≤ om p l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G_nonneg _ _ _) (le_of_lt (p.data.m_pos i))

lemma m_le_om (p : Parameters K J) (l : Fin K) : p.data.m l ≤ om p l := by
  have := om_rec p l
  have : 0 ≤ ∑ k, p.data.P l k * om p k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (p.data.P_nonneg _ _) (om_nonneg p k)
  linarith

lemma pt_ineq {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) (hq : 0 < q) :
    x * Real.log q + x - y * q ≤ x * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; simp; positivity
  · have hy' : 0 < y := lt_of_le_of_ne hy (fun h' => by have := hxy h'.symm; linarith)
    have ht : 0 < x / (y * q) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos ht
    have e1 : Real.log (x / (y * q)) = Real.log (x / y) - Real.log q := by
      rw [show x / (y * q) = (x / y) / q by field_simp, Real.log_div (by positivity) hq.ne']
    have e2 : (x / (y * q))⁻¹ = y * q / x := by rw [inv_div]
    rw [e1, e2] at h1
    have : x * (1 - y * q / x) = x - y * q := by field_simp
    nlinarith

lemma logsum_ineq {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) (hc : 0 ≤ c)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, y i = 0 → x i = 0)
    (hY : 0 < c + ∑ i, y i) :
    (c + ∑ i, x i) * Real.log ((c + ∑ i, x i) / (c + ∑ i, y i)) ≤
      ∑ i, x i * Real.log (x i / y i) := by
  set X := c + ∑ i, x i
  set Y := c + ∑ i, y i
  have hX0 : 0 ≤ X := add_nonneg hc (Finset.sum_nonneg fun i _ => hx i)
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h]; simp
    have hs : ∑ i, x i = 0 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hx i
      have : X = c + ∑ i, x i := rfl
      linarith
    have hxi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hs
    rw [Finset.sum_eq_zero fun i hi => by rw [hxi i hi]; simp]
  · have hq : 0 < X / Y := div_pos h hY
    have hterm : ∀ i, x i * Real.log (X / Y) + x i - y i * (X / Y) ≤ x i * Real.log (x i / y i) :=
      fun i => pt_ineq (hx i) (hy i) (hxy i) hq
    have hc' : c * Real.log (X / Y) + c - c * (X / Y) ≤ 0 := by
      rcases eq_or_lt_of_le hc with h0 | h0
      · rw [← h0]; simp
      · have := pt_ineq hc hc (fun h => h) hq
        rw [div_self h0.ne', Real.log_one, mul_zero] at this; exact this
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hYq : Y * (X / Y) = X := by field_simp
    have : X * Real.log (X / Y) = c * Real.log (X / Y) + (∑ i, x i) * Real.log (X / Y) := by
      simp only [X]; ring
    rw [this]
    have hXY : X = c + ∑ i, x i := rfl
    have hYY : Y = c + ∑ i, y i := rfl
    nlinarith [hYq]

lemma pert_ineq {lam b e A : ℝ} (hl : 0 < lam) (hb : 0 ≤ b) (he : 0 ≤ e) (hA : b + e ≤ A) :
    (b + e) * Real.log ((b + e) / lam) ≤
      b * Real.log (b / lam) + e * (1 + |Real.log (A / lam)|) := by
  rcases eq_or_lt_of_le (add_nonneg hb he) with h | h
  · have hb0 : b = 0 := by linarith
    have he0 : e = 0 := by linarith
    subst hb0; subst he0; simp
  · have h1 : e * Real.log ((b + e) / lam) ≤ e * |Real.log (A / lam)| := by
      apply mul_le_mul_of_nonneg_left _ he
      exact (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hA hl.le)).trans
        (le_abs_self _)
    have h2 : b * Real.log ((b + e) / lam) ≤ b * Real.log (b / lam) + e := by
      rcases eq_or_lt_of_le hb with h0 | h0
      · rw [← h0]; simp; exact he
      · have : Real.log ((b + e) / lam) = Real.log (b / lam) + Real.log ((b + e) / b) := by
          rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
        rw [this, mul_add]
        have := Real.log_le_sub_one_of_pos (show 0 < (b + e) / b by positivity)
        have : b * Real.log ((b + e) / b) ≤ b * ((b + e) / b - 1) :=
          mul_le_mul_of_nonneg_left this hb
        have e3 : b * ((b + e) / b - 1) = e := by field_simp; ring
        linarith
    nlinarith

lemma quad_ineq {u M : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) :
    (u - 1) ^ 2 / (2 * (M + 1)) ≤ u * Real.log u - (u - 1) := by
  have hM : 0 ≤ M := hu.trans huM
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]; simp
    have h1 : (M + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : (0:ℝ) ≤ (M + 1)⁻¹ := by positivity
    nlinarith
  · set s := Real.sqrt u with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h
    have hss : s ^ 2 = u := Real.sq_sqrt hu
    have hlog : Real.log u = 2 * Real.log s := by
      rw [hs, Real.log_sqrt hu]; ring
    have h1 := Real.one_sub_inv_le_log_of_pos hs0
    have h2 : u * Real.log u ≥ 2 * u - 2 * s := by
      rw [hlog]
      have : u * (1 - s⁻¹) = u - s := by
        rw [← hss]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hu]
    have h3 : (u - 1) ^ 2 ≤ 2 * (M + 1) * (s - 1) ^ 2 := by
      have : (u - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by rw [← hss]; ring
      rw [this]
      have : (s + 1) ^ 2 ≤ 2 * (M + 1) := by nlinarith [sq_nonneg (s - 1)]
      nlinarith [sq_nonneg (s - 1)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s - 1)]

noncomputable def hh (p : Parameters K J) (κ : ℝ) (k : Fin K) (x : ℝ) : ℝ :=
  if 0 < arrivalRate p k then x * Real.log (x / arrivalRate p k) else κ * om p k * x

noncomputable def aa (p : Parameters K J) (d : Fin K → ℝ) (k : Fin K) : ℝ :=
  p.data.lam k + ∑ l, p.data.P l k * d l

noncomputable def ww (p : Parameters K J) (d : Fin K → ℝ) (j : Fin J) : ℝ :=
  ∑ k, if p.data.p k = j then p.data.m k * (aa p d k - d k) else 0

noncomputable def Mst (p : Parameters K J) (j : Fin J) : ℝ :=
  p.data.m (Function.surjInv p.station_onto j)

lemma m_eq_Mst (p : Parameters K J) (hk : KellyType p) (k : Fin K) :
    p.data.m k = Mst p (p.data.p k) :=
  hk _ _ (Function.surjInv_eq p.station_onto _).symm

lemma Mst_pos (p : Parameters K J) (j : Fin J) : 0 < Mst p j := p.data.m_pos _

noncomputable def mmin (p : Parameters K J) : ℝ := 1 / (1 + ∑ k, 1 / p.data.m k)
noncomputable def mmax (p : Parameters K J) : ℝ := ∑ k, p.data.m k
noncomputable def Amax (p : Parameters K J) : ℝ := ∑ k, p.data.lam k + ∑ l, 1 / p.data.m l
noncomputable def Bw (p : Parameters K J) : ℝ := ∑ k, p.data.m k * Amax p
noncomputable def C1 (p : Parameters K J) : ℝ := 1 + ∑ k, |Real.log (Amax p / arrivalRate p k)|

lemma inv_m_sum_nonneg (p : Parameters K J) : 0 ≤ ∑ k, 1 / p.data.m k :=
  Finset.sum_nonneg fun k _ => le_of_lt (one_div_pos.2 (p.data.m_pos k))

lemma mmin_pos (p : Parameters K J) : 0 < mmin p := by
  unfold mmin; have := inv_m_sum_nonneg p; positivity

lemma mmin_le (p : Parameters K J) (k : Fin K) : mmin p ≤ p.data.m k := by
  unfold mmin
  have hm := p.data.m_pos k
  have h1 : 1 / p.data.m k ≤ ∑ k, 1 / p.data.m k :=
    Finset.single_le_sum (fun l _ => le_of_lt (one_div_pos.2 (p.data.m_pos l))) (Finset.mem_univ k)
  rw [div_le_iff₀ (by have := inv_m_sum_nonneg p; positivity)]
  have : p.data.m k * (1 / p.data.m k) = 1 := by field_simp
  nlinarith

lemma m_le_mmax (p : Parameters K J) (k : Fin K) : p.data.m k ≤ mmax p :=
  Finset.single_le_sum (fun l _ => le_of_lt (p.data.m_pos l)) (Finset.mem_univ k)

lemma mmax_pos (p : Parameters K J) : 0 < mmax p :=
  lt_of_lt_of_le (p.data.m_pos ⟨0, p.classes_pos⟩) (m_le_mmax p _)

lemma Mst_le (p : Parameters K J) (j : Fin J) : Mst p j ≤ mmax p := m_le_mmax p _

lemma Amax_nonneg (p : Parameters K J) : 0 ≤ Amax p :=
  add_nonneg (Finset.sum_nonneg fun k _ => p.data.lam_nonneg k) (inv_m_sum_nonneg p)

lemma Bw_nonneg (p : Parameters K J) : 0 ≤ Bw p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (p.data.m_pos k)) (Amax_nonneg p)

lemma C1_ge (p : Parameters K J) (k : Fin K) :
    1 + |Real.log (Amax p / arrivalRate p k)| ≤ C1 p := by
  unfold C1
  have := Finset.single_le_sum (f := fun k => |Real.log (Amax p / arrivalRate p k)|)
    (fun l _ => abs_nonneg _) (Finset.mem_univ k)
  linarith

lemma C1_nonneg (p : Parameters K J) : 0 ≤ C1 p := by
  unfold C1; have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
    abs_nonneg (Real.log (Amax p / arrivalRate p k)); linarith

lemma fiber_sum (p : Parameters K J) (f : Fin K → ℝ) :
    ∑ k, f k = ∑ j, ∑ k, (if p.data.p k = j then f k else 0) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp

section PW
variable (p : Parameters K J) (d : Fin K → ℝ) (y : Fin J → ℝ)

lemma aa_nonneg (hd : ∀ k, 0 ≤ d k) (k : Fin K) : 0 ≤ aa p d k :=
  add_nonneg (p.data.lam_nonneg k)
    (Finset.sum_nonneg fun l _ => mul_nonneg (p.data.P_nonneg _ _) (hd l))

lemma d_le (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (l : Fin K) :
    d l ≤ 1 / p.data.m l := by
  have h := hbal (p.data.p l)
  have h1 : p.data.m l * d l ≤ ∑ k, if p.data.p k = p.data.p l then p.data.m k * d k else 0 := by
    have := Finset.single_le_sum (f := fun k => if p.data.p k = p.data.p l then p.data.m k * d k
      else 0) (fun k _ => by
        split_ifs
        · exact mul_nonneg (le_of_lt (p.data.m_pos k)) (hd k)
        · exact le_refl 0) (Finset.mem_univ l)
    simpa using this
  have hm := p.data.m_pos l
  rw [le_div_iff₀ hm]; have := hy (p.data.p l); nlinarith

lemma aa_le (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (k : Fin K) :
    aa p d k ≤ Amax p := by
  unfold aa Amax
  have h1 : p.data.lam k ≤ ∑ k, p.data.lam k :=
    Finset.single_le_sum (fun l _ => p.data.lam_nonneg l) (Finset.mem_univ k)
  have h2 : ∑ l, p.data.P l k * d l ≤ ∑ l, 1 / p.data.m l := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hP : p.data.P l k ≤ 1 := by
      have := Finset.single_le_sum (fun i _ => p.data.P_nonneg l i) (Finset.mem_univ k)
      exact this.trans (p.data.P_rowsum l)
    have := d_le p d y hd hy hbal l
    have := hd l
    calc p.data.P l k * d l ≤ 1 * d l := mul_le_mul_of_nonneg_right hP (hd l)
      _ ≤ 1 / p.data.m l := by linarith
  linarith

lemma u_eq (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1)
    (j : Fin J) :
    1 + ww p d j = (∑ k, if p.data.p k = j then p.data.m k * aa p d k else 0) + y j := by
  have h := hbal j
  unfold ww
  have : (∑ k, if p.data.p k = j then p.data.m k * (aa p d k - d k) else 0) =
      (∑ k, if p.data.p k = j then p.data.m k * aa p d k else 0) -
      (∑ k, if p.data.p k = j then p.data.m k * d k else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [this]; linarith

lemma ww_le (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (j : Fin J) :
    ww p d j ≤ Bw p := by
  unfold ww Bw
  refine Finset.sum_le_sum fun k _ => ?_
  have hm := p.data.m_pos k
  have h1 := aa_le p d y hd hy hbal k
  have h2 := hd k
  split_ifs
  · nlinarith
  · exact mul_nonneg hm.le (Amax_nonneg p)

lemma u_nonneg (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (j : Fin J) :
    0 ≤ 1 + ww p d j := by
  rw [u_eq p d y hbal j]
  refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (hy j)
  split_ifs
  · exact mul_nonneg (p.data.m_pos k).le (aa_nonneg p d hd k)
  · exact le_refl 0

lemma u_zero (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (k : Fin K)
    (h0 : 1 + ww p d (p.data.p k) = 0) : aa p d k = 0 := by
  rw [u_eq p d y hbal] at h0
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if p.data.p i = p.data.p k then
      p.data.m i * aa p d i else 0) := fun i _ => by
    split_ifs
    · exact mul_nonneg (p.data.m_pos i).le (aa_nonneg p d hd i)
    · exact le_refl 0
  have hs := Finset.sum_nonneg hnn
  have hyk := hy (p.data.p k)
  have hsum : (∑ i, if p.data.p i = p.data.p k then p.data.m i * aa p d i else 0) = 0 := by
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum k (Finset.mem_univ k)
  rw [if_pos rfl] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (p.data.m_pos k).ne'
  · exact h

lemma hh_zero (κ : ℝ) (k : Fin K) : hh p κ k 0 = 0 := by unfold hh; split_ifs <;> simp

lemma persp (κ : ℝ) (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (k : Fin K) :
    (1 + ww p d (p.data.p k)) * hh p κ k (aa p d k / (1 + ww p d (p.data.p k))) =
      hh p κ k (aa p d k) - (if 0 < arrivalRate p k then
        aa p d k * Real.log (1 + ww p d (p.data.p k)) else 0) := by
  set u := 1 + ww p d (p.data.p k) with hu
  have hu0 : 0 ≤ u := u_nonneg p d y hd hy hbal _
  rcases eq_or_lt_of_le hu0 with h | h
  · have ha : aa p d k = 0 := u_zero p d y hd hy hbal k h.symm
    rw [← h, ha, hh_zero]; simp
  · have ha := aa_nonneg p d hd k
    unfold hh
    split_ifs with hl
    · rcases eq_or_lt_of_le ha with ha0 | ha0
      · rw [← ha0]; simp
      · have e1 : aa p d k / u / arrivalRate p k = (aa p d k / arrivalRate p k) / u := by ring
        rw [e1, Real.log_div (by positivity) h.ne']
        field_simp
    · rw [sub_zero]; field_simp

lemma pos_bound (κ : ℝ) (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) (k : Fin K)
    (hk : 0 < arrivalRate p k) :
    hh p κ k (aa p d k) ≤ (∑ l, if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0)
      + C1 p * ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) := by
  set b := p.data.lam k + ∑ l, (if 0 < arrivalRate p l then p.data.P l k * d l else 0)
  set e := ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l)
  have hab : aa p d k = b + e := by
    unfold aa; simp only [b, e]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  have he : 0 ≤ e := Finset.sum_nonneg fun l _ => by
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (p.data.P_nonneg _ _) (hd l)
  have hb : 0 ≤ b := add_nonneg (p.data.lam_nonneg k) (Finset.sum_nonneg fun l _ => by
    split_ifs
    · exact mul_nonneg (p.data.P_nonneg _ _) (hd l)
    · exact le_refl 0)
  have hls := logsum_ineq (p.data.lam k)
    (fun l => if 0 < arrivalRate p l then p.data.P l k * d l else 0)
    (fun l => p.data.P l k * arrivalRate p l) (p.data.lam_nonneg k)
    (fun l => show 0 ≤ (if 0 < arrivalRate p l then p.data.P l k * d l else 0) by
      split_ifs
      · exact mul_nonneg (p.data.P_nonneg _ _) (hd l)
      · exact le_refl 0)
    (fun l => mul_nonneg (p.data.P_nonneg _ _) (lam_nonneg p l))
    (fun l (h : p.data.P l k * arrivalRate p l = 0) =>
      show (if 0 < arrivalRate p l then p.data.P l k * d l else 0) = 0 by
      split_ifs with hl
      · rcases mul_eq_zero.1 h with h' | h'
        · rw [h']; ring
        · linarith
      · rfl)
    (by rw [← traffic]; exact hk)
  rw [← traffic] at hls
  have hterm : ∀ l, (if 0 < arrivalRate p l then p.data.P l k * d l else 0) *
      Real.log ((if 0 < arrivalRate p l then p.data.P l k * d l else 0) /
        (p.data.P l k * arrivalRate p l)) =
      (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) := by
    intro l
    split_ifs with hl
    · unfold hh; rw [if_pos hl]
      rcases eq_or_lt_of_le (p.data.P_nonneg l k) with h0 | h0
      · rw [← h0]; simp
      · rw [mul_div_mul_left _ _ h0.ne']; ring
    · simp
  simp_rw [hterm] at hls
  have hpert := pert_ineq hk hb he (show b + e ≤ Amax p by
    rw [← hab]; exact aa_le p d y hd hy hbal k)
  have hC := C1_ge p k
  have : e * (1 + |Real.log (Amax p / arrivalRate p k)|) ≤ e * C1 p :=
    mul_le_mul_of_nonneg_left hC he
  have hhk : hh p κ k (aa p d k) = (b + e) * Real.log ((b + e) / arrivalRate p k) := by
    unfold hh; rw [if_pos hk, hab]
  rw [hhk]
  linarith

lemma zero_aa (k : Fin K) (hk : ¬ 0 < arrivalRate p k) :
    aa p d k = ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) := by
  unfold aa
  rw [(zero_rate p k hk).1, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [noroute p k l hk hl]; ring
  · rfl

lemma sum_alog (hk : KellyType p)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1)
    (hcomp : ∀ j, y j ≠ 0 → ww p d j = 0) :
    ∑ k, aa p d k * Real.log (1 + ww p d (p.data.p k)) =
      ∑ j, (1 + ww p d j) * Real.log (1 + ww p d j) / Mst p j := by
  rw [fiber_sum p]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hM := (Mst_pos p j).ne'
  have e1 : ∀ k, (if p.data.p k = j then aa p d k * Real.log (1 + ww p d (p.data.p k)) else 0) =
      (if p.data.p k = j then p.data.m k * aa p d k else 0) *
        (Real.log (1 + ww p d j) / Mst p j) := by
    intro k; split_ifs with h
    · rw [m_eq_Mst p hk k, h]; field_simp
    · simp
  simp_rw [e1, ← Finset.sum_mul]
  have hu := u_eq p d y hbal j
  have hyl : y j * Real.log (1 + ww p d j) = 0 := by
    by_cases hy0 : y j = 0
    · rw [hy0, zero_mul]
    · rw [hcomp j hy0]; simp
  rw [show (∑ k, if p.data.p k = j then p.data.m k * aa p d k else 0) = 1 + ww p d j - y j by
    linarith]
  calc (1 + ww p d j - y j) * (Real.log (1 + ww p d j) / Mst p j)
      = ((1 + ww p d j) * Real.log (1 + ww p d j) - y j * Real.log (1 + ww p d j)) / Mst p j := by
        ring
    _ = _ := by rw [hyl, sub_zero]

lemma sum_amd (hk : KellyType p) :
    ∑ k, (aa p d k - d k) = ∑ j, ww p d j / Mst p j := by
  rw [fiber_sum p]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hM := (Mst_pos p j).ne'
  unfold ww; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [m_eq_Mst p hk k, h]; field_simp
  · simp

lemma E_sum (hd : ∀ k, 0 ≤ d k) :
    ∑ k, ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) ≤
      ∑ l, (if 0 < arrivalRate p l then 0 else d l) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs
  · simp
  · rw [← Finset.sum_mul]
    have := p.data.P_rowsum l
    have := hd l
    nlinarith

lemma Z0_nonneg (hd : ∀ k, 0 ≤ d k) : 0 ≤ ∑ l, (if 0 < arrivalRate p l then 0 else d l) :=
  Finset.sum_nonneg fun l _ => by split_ifs; exact le_refl 0; exact hd l

lemma zero_alog (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) :
    ∑ k, (if 0 < arrivalRate p k then 0 else aa p d k * Real.log (1 + ww p d (p.data.p k))) ≤
      Bw p * ∑ l, (if 0 < arrivalRate p l then 0 else d l) := by
  have hlog : ∀ j, Real.log (1 + ww p d j) ≤ Bw p := by
    intro j
    rcases eq_or_lt_of_le (u_nonneg p d y hd hy hbal j) with h | h
    · rw [← h, Real.log_zero]; exact Bw_nonneg p
    · have := Real.log_le_sub_one_of_pos h
      have := ww_le p d y hd hy hbal j
      linarith
  have h1 : ∀ k, (if 0 < arrivalRate p k then 0 else aa p d k * Real.log (1 + ww p d (p.data.p k)))
      ≤ Bw p * ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) := by
    intro k
    split_ifs with hk
    · exact mul_nonneg (Bw_nonneg p) (Finset.sum_nonneg fun l _ => by
        split_ifs; exact le_refl 0; exact mul_nonneg (p.data.P_nonneg _ _) (hd l))
    · rw [← zero_aa p d k hk, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlog _) (aa_nonneg p d hd k)
  calc _ ≤ ∑ k, Bw p * ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = Bw p * ∑ k, ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (E_sum p d hd) (Bw_nonneg p)

lemma traffic_identity :
    ∑ l, (d l - arrivalRate p l) * (1 - ∑ k, p.data.P l k) = -∑ k, (aa p d k - d k) := by
  have t1 : ∑ l, d l * ∑ k, p.data.P l k = ∑ k, ∑ l, p.data.P l k * d l := by
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, mul_comm]
  have t2 : ∑ l, arrivalRate p l * ∑ k, p.data.P l k = ∑ k, ∑ l, p.data.P l k * arrivalRate p l := by
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, mul_comm]
  have t3 : ∑ k, arrivalRate p k = ∑ k, p.data.lam k + ∑ k, ∑ l, p.data.P l k * arrivalRate p l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => traffic p k
  have e : ∑ l, (d l - arrivalRate p l) * (1 - ∑ k, p.data.P l k) =
      ∑ l, d l - ∑ l, d l * ∑ k, p.data.P l k - ∑ l, arrivalRate p l +
        ∑ l, arrivalRate p l * ∑ k, p.data.P l k := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ k, (aa p d k - d k) = ∑ k, p.data.lam k + ∑ k, ∑ l, p.data.P l k * d l - ∑ k, d k := by
    unfold aa; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e, e2, t1, t2, t3]; ring

lemma pos_part (κ : ℝ) (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1) :
    ∑ l, (d l - arrivalRate p l) * (1 - ∑ k, p.data.P l k) -
      (1 + C1 p) * ∑ l, (if 0 < arrivalRate p l then 0 else d l) ≤
    ∑ k, (if 0 < arrivalRate p k then hh p κ k (d k) - hh p κ k (aa p d k) else 0) := by
  set e : Fin K → ℝ := fun k => ∑ l, (if 0 < arrivalRate p l then 0 else p.data.P l k * d l)
  have he : ∀ k, 0 ≤ e k := fun k => Finset.sum_nonneg fun l _ => by
    split_ifs; exact le_refl 0; exact mul_nonneg (p.data.P_nonneg _ _) (hd l)

  have s1 : ∀ k, (if 0 < arrivalRate p k then hh p κ k (d k) -
      ∑ l, (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0) - C1 p * e k
      ≤ (if 0 < arrivalRate p k then hh p κ k (d k) - hh p κ k (aa p d k) else 0) := by
    intro k
    have hC := mul_nonneg (C1_nonneg p) (he k)
    split_ifs with hk
    · have := pos_bound p d y κ hd hy hbal k hk
      linarith
    · linarith

  have s2 : ∀ l, ∑ k, (if 0 < arrivalRate p k then
      (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0) =
      (if 0 < arrivalRate p l then hh p κ l (d l) * ∑ k, p.data.P l k else 0) := by
    intro l
    split_ifs with hl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · ring
      · rw [noroute p k l hk hl]; ring
    · simp
  have s2' : ∑ k, (if 0 < arrivalRate p k then hh p κ k (d k) -
      ∑ l, (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0) =
      ∑ l, (if 0 < arrivalRate p l then hh p κ l (d l) * (1 - ∑ k, p.data.P l k) else 0) := by
    have : ∀ k, (if 0 < arrivalRate p k then hh p κ k (d k) -
        ∑ l, (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0) =
        (if 0 < arrivalRate p k then hh p κ k (d k) else 0) - ∑ l, (if 0 < arrivalRate p k then
          (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0) := by
      intro k; split_ifs <;> simp
    simp_rw [this, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun k l => if 0 < arrivalRate p k then
          (if 0 < arrivalRate p l then p.data.P l k * hh p κ l (d l) else 0) else 0)]
    simp_rw [s2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

  have s3 : ∀ l, (d l - arrivalRate p l) * (1 - ∑ k, p.data.P l k) -
      (if 0 < arrivalRate p l then 0 else d l) ≤
      (if 0 < arrivalRate p l then hh p κ l (d l) * (1 - ∑ k, p.data.P l k) else 0) := by
    intro l
    have hr0 : 0 ≤ 1 - ∑ k, p.data.P l k := by linarith [p.data.P_rowsum l]
    have hr1 : 1 - ∑ k, p.data.P l k ≤ 1 := by
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => p.data.P_nonneg l k]
    split_ifs with hl
    · have hpt := pt_ineq (hd l) (lam_nonneg p l) (fun h => by linarith) one_pos
      rw [Real.log_one, mul_zero, zero_add, mul_one] at hpt
      have : hh p κ l (d l) = d l * Real.log (d l / arrivalRate p l) := by
        unfold hh; rw [if_pos hl]
      rw [this, sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) hr0
    · have hl0 : arrivalRate p l = 0 := le_antisymm (not_lt.1 hl) (lam_nonneg p l)
      rw [hl0, sub_zero]
      nlinarith [hd l]
  have hs1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => s1 k
  rw [Finset.sum_sub_distrib, s2', ← Finset.mul_sum] at hs1
  have hs3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => s3 l
  rw [Finset.sum_sub_distrib] at hs3
  have hE := E_sum p d hd
  have hEe : ∑ k, e k ≤ ∑ l, (if 0 < arrivalRate p l then 0 else d l) := hE
  have := mul_le_mul_of_nonneg_left hEe (C1_nonneg p)
  linarith

lemma zero_part (κ : ℝ) (hκ : 0 ≤ κ) (hd : ∀ k, 0 ≤ d k) :
    κ * mmin p * ∑ l, (if 0 < arrivalRate p l then 0 else d l) ≤
    ∑ k, (if 0 < arrivalRate p k then 0 else hh p κ k (d k) - hh p κ k (aa p d k)) := by
  have e1 : ∀ k, (if 0 < arrivalRate p k then 0 else hh p κ k (d k) - hh p κ k (aa p d k)) =
      κ * ((if 0 < arrivalRate p k then 0 else om p k * d k) -
        ∑ l, (if 0 < arrivalRate p k then 0 else
          (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) * om p k)) := by
    intro k
    split_ifs with hk
    · simp
    · unfold hh; rw [if_neg hk, if_neg hk, zero_aa p d k hk, ← Finset.sum_mul]; ring
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm (f := fun k l =>
    (if 0 < arrivalRate p k then 0 else
          (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) * om p k))]
  have h2 : ∀ l, ∑ k, (if 0 < arrivalRate p k then 0 else
          (if 0 < arrivalRate p l then 0 else p.data.P l k * d l) * om p k) ≤
      (if 0 < arrivalRate p l then 0 else d l * (om p l - p.data.m l)) := by
    intro l
    split_ifs with hl
    · simp
    · have hr := om_rec p l
      have : ∑ k, (if 0 < arrivalRate p k then 0 else p.data.P l k * d l * om p k) ≤
          ∑ k, p.data.P l k * d l * om p k := Finset.sum_le_sum fun k _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (p.data.P_nonneg _ _) (hd l)) (om_nonneg p k)
        · exact le_refl _
      have e3 : ∑ k, p.data.P l k * d l * om p k = d l * ∑ k, p.data.P l k * om p k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have e4 : d l * (om p l - p.data.m l) = d l * ∑ k, p.data.P l k * om p k := by
        rw [hr]; ring
      linarith
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h2 l
  have h4 : ∀ l, mmin p * (if 0 < arrivalRate p l then 0 else d l) ≤
      (if 0 < arrivalRate p l then 0 else om p l * d l) -
        (if 0 < arrivalRate p l then 0 else d l * (om p l - p.data.m l)) := by
    intro l; split_ifs
    · simp
    · have := mmin_le p l; have := hd l; nlinarith
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h4 l
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h5
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ
  linarith

end PW

noncomputable def kap0 (p : Parameters K J) : ℝ := (1 + C1 p + Bw p) / mmin p + 2 / mmin p
noncomputable def cpw (p : Parameters K J) : ℝ := 1 / (2 * (Bw p + 2) * mmax p)

lemma kap0_nonneg (p : Parameters K J) : 0 ≤ kap0 p := by
  unfold kap0; have := mmin_pos p; have := C1_nonneg p; have := Bw_nonneg p; positivity

lemma cpw_pos (p : Parameters K J) : 0 < cpw p := by
  unfold cpw; have := mmax_pos p; have := Bw_nonneg p; positivity

theorem pw (p : Parameters K J) (hk : KellyType p) (κ : ℝ) (hκ : kap0 p ≤ κ)
    (d : Fin K → ℝ) (y : Fin J → ℝ) (hd : ∀ k, 0 ≤ d k) (hy : ∀ j, 0 ≤ y j)
    (hbal : ∀ j, (∑ k, if p.data.p k = j then p.data.m k * d k else 0) + y j = 1)
    (hcomp : ∀ j, y j ≠ 0 → ww p d j = 0) :
    cpw p * ∑ j, (ww p d j) ^ 2 ≤ ∑ k, (hh p κ k (d k) - (1 + ww p d (p.data.p k)) *
        hh p κ k (aa p d k / (1 + ww p d (p.data.p k)))) := by
  have hκ0 : 0 ≤ κ := (kap0_nonneg p).trans hκ
  have hmm := mmin_pos p
  have hκm : 1 + C1 p + Bw p ≤ κ * mmin p := by
    have : (1 + C1 p + Bw p) / mmin p ≤ κ := by
      have : 0 ≤ 2 / mmin p := by positivity
      unfold kap0 at hκ; linarith
    rwa [div_le_iff₀ hmm] at this
  have e1 : ∀ k, hh p κ k (d k) - (1 + ww p d (p.data.p k)) *
        hh p κ k (aa p d k / (1 + ww p d (p.data.p k))) =
      (hh p κ k (d k) - hh p κ k (aa p d k)) + aa p d k * Real.log (1 + ww p d (p.data.p k)) -
        (if 0 < arrivalRate p k then 0 else aa p d k * Real.log (1 + ww p d (p.data.p k))) := by
    intro k; rw [persp p d y κ hd hy hbal k]; split_ifs <;> ring
  simp_rw [e1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_alog p d y hk hbal hcomp]
  have hsplit : ∑ k, (hh p κ k (d k) - hh p κ k (aa p d k)) =
      ∑ k, (if 0 < arrivalRate p k then hh p κ k (d k) - hh p κ k (aa p d k) else 0) +
      ∑ k, (if 0 < arrivalRate p k then 0 else hh p κ k (d k) - hh p κ k (aa p d k)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [hsplit]
  have hP := pos_part p d y κ hd hy hbal
  have hZ := zero_part p d κ hκ0 hd
  have hA := zero_alog p d y hd hy hbal
  have hT := traffic_identity p d
  have hS := sum_amd p d hk
  have hZ0 := Z0_nonneg p d hd
  have hq : cpw p * ∑ j, (ww p d j) ^ 2 ≤
      ∑ j, (1 + ww p d j) * Real.log (1 + ww p d j) / Mst p j - ∑ j, ww p d j / Mst p j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hu := u_nonneg p d y hd hy hbal j
    have hw := ww_le p d y hd hy hbal j
    have hqi := quad_ineq hu (show 1 + ww p d j ≤ 1 + Bw p by linarith)
    have hMp := Mst_pos p j
    have hMl := Mst_le p j
    have hB := Bw_nonneg p
    rw [← sub_div, le_div_iff₀ hMp]
    have e : (1 + ww p d j - 1) = ww p d j := by ring
    rw [e] at hqi
    have hfrac : Mst p j / mmax p ≤ 1 := (div_le_one (mmax_pos p)).2 hMl
    have hmx := mmax_pos p
    have e2 : cpw p * ww p d j ^ 2 * Mst p j =
        ww p d j ^ 2 / (2 * (1 + Bw p + 1)) * (Mst p j / mmax p) := by
      unfold cpw; field_simp; ring
    have h0 : 0 ≤ ww p d j ^ 2 / (2 * (1 + Bw p + 1)) := by positivity
    rw [e2]
    calc ww p d j ^ 2 / (2 * (1 + Bw p + 1)) * (Mst p j / mmax p)
        ≤ ww p d j ^ 2 / (2 * (1 + Bw p + 1)) * 1 := mul_le_mul_of_nonneg_left hfrac h0
      _ ≤ _ := by rw [mul_one]; linarith
  have hprod := mul_le_mul_of_nonneg_right hκm hZ0
  nlinarith

end BQ4_FS
namespace BQ4_FS

lemma lip_null_image {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {N : Set ℝ}
    (hN : volume N = 0) : volume (φ '' N) = 0 := by
  have := hφ.hausdorffMeasure_image_le (d := 1) zero_le_one N
  simp only [MeasureTheory.hausdorffMeasure_real] at this
  rw [hN, mul_zero] at this
  exact le_antisymm this bot_le

lemma nondiff_null {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    volume {x | ¬ DifferentiableAt ℝ φ x} = 0 :=
  ae_iff.1 hφ.ae_differentiableAt_real

lemma cv_formula {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (hmono : Monotone φ)
    (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ r in φ a..φ b, g r = ∫ s in a..b, deriv φ s * g (φ s) := by
  set S := Ioo a b ∩ {x | DifferentiableAt ℝ φ x} with hSdef
  have hS : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ φ)
  have hder : ∀ x ∈ S, HasDerivWithinAt φ (deriv φ x) S x :=
    fun x hx => hx.2.hasDerivAt.hasDerivWithinAt
  have key := integral_image_eq_integral_deriv_smul_of_monotoneOn hS hder (hmono.monotoneOn S) g
  simp only [smul_eq_mul] at key
  have hnull := nondiff_null hφ
  have hbad : volume (Icc a b \ S) = 0 := by
    refine measure_mono_null (t := {a} ∪ {b} ∪ {x | ¬ DifferentiableAt ℝ φ x}) ?_ ?_
    · intro x ⟨hx1, hx2⟩
      by_cases ha : x = a
      · left; left; exact ha
      by_cases hb : x = b
      · left; right; exact hb
      right
      intro hd
      exact hx2 ⟨⟨lt_of_le_of_ne hx1.1 (Ne.symm ha), lt_of_le_of_ne hx1.2 hb⟩, hd⟩
    · rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨measure_singleton a, measure_singleton b⟩, hnull⟩
  have hSI : S =ᵐ[volume] Ioc a b := by
    rw [ae_eq_set]
    constructor
    · have : S \ Ioc a b = ∅ := sdiff_eq_empty.2 (fun x hx => Ioo_subset_Ioc_self hx.1)
      rw [this]; exact measure_empty
    · exact measure_mono_null (show Ioc a b \ S ⊆ Icc a b \ S from
        fun x hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩) hbad
  have himg : (φ '' S) =ᵐ[volume] Ioc (φ a) (φ b) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := {φ a}) ?_ (measure_singleton _)
      rintro v ⟨⟨x, hx, rfl⟩, hv⟩
      have h1 : φ a ≤ φ x := hmono hx.1.1.le
      have h2 : φ x ≤ φ b := hmono hx.1.2.le
      by_contra hne
      exact hv ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
    · refine measure_mono_null (t := φ '' (Icc a b \ S)) ?_ (lip_null_image hφ hbad)
      rintro v ⟨hv, hvS⟩
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab hφ.continuous.continuousOn
        (Ioc_subset_Icc_self hv)
      exact ⟨x, ⟨hx, fun hxS => hvS ⟨x, hxS, rfl⟩⟩, rfl⟩
  rw [intervalIntegral.integral_of_le (hmono hab), intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set himg, key, setIntegral_congr_set hSI]

lemma cv_null {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (hmono : Monotone φ)
    {N : Set ℝ} (hNm : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ s, deriv φ s = 0 ∨ φ s ∉ N := by
  set S := {x | DifferentiableAt ℝ φ x}
  have hS : MeasurableSet S := measurableSet_of_differentiableAt ℝ φ
  have hder : ∀ x ∈ S, HasDerivWithinAt φ (deriv φ x) S x :=
    fun x hx => (show DifferentiableAt ℝ φ x from hx).hasDerivAt.hasDerivWithinAt
  have key := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hS hder
    (hmono.monotoneOn S) (N.indicator 1)
  have hL : ∫⁻ x in φ '' S, N.indicator 1 x = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in φ '' S, N.indicator 1 x ≤ ∫⁻ x, N.indicator 1 x := setLIntegral_le_lintegral _ _
      _ = volume N := lintegral_indicator_one₀ hNm.nullMeasurableSet
      _ = 0 := hN0
  rw [hL] at key
  have hmeas : Measurable fun x => ENNReal.ofReal (deriv φ x) * N.indicator 1 (φ x) :=
    (measurable_deriv φ).ennreal_ofReal.mul
      ((measurable_one.indicator hNm).comp hφ.continuous.measurable)
  have h0 := (lintegral_eq_zero_iff hmeas).1 key.symm
  rw [EventuallyEq, ae_restrict_iff' hS] at h0
  filter_upwards [h0, hφ.ae_differentiableAt_real] with x hx hxd
  have := hx hxd
  simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero] at this
  rcases this with h | h
  · left; exact le_antisymm h (hmono.deriv_nonneg)
  · right; intro hxN; simp [Set.indicator_of_mem hxN] at h

lemma ftc_lip {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (a b : ℝ) :
    ∫ x in a..b, deriv f x = f b - f a :=
  (hf.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.integral_deriv_eq_sub

lemma ext_lip (f : ℝ → ℝ) (L : ℝ≥0)
    (h : ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ L * (t - s)) :
    LipschitzWith L (fun t => f (max t 0)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  have hm := abs_max_sub_max_le_abs x y (0:ℝ)
  have key : |f (max x 0) - f (max y 0)| ≤ L * |max x 0 - max y 0| := by
    rcases le_total (max y 0) (max x 0) with hxy | hxy
    · have := h (max y 0) (max x 0) (le_max_right _ _) hxy
      rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact this
    · have := h (max x 0) (max y 0) (le_max_right _ _) hxy
      rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 hxy)]
      rw [neg_sub]; exact this
  exact key.trans (mul_le_mul_of_nonneg_left hm L.2)

lemma ii_of_bound {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hb x)

lemma cs_ineq {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) {a b : ℝ}
    (hab : a ≤ b) : (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  set I := ∫ x in a..b, f x
  set q := I / (b - a)
  have hf2 : ∀ x, |f x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hb x; have := abs_nonneg (f x)
    nlinarith [sq_abs (f x)]
  have i1 := ii_of_bound hm hb a b
  have i2 := ii_of_bound (hm.pow_const 2) hf2 a b
  have hnn : 0 ≤ ∫ x in a..b, (f x - q) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have e : ∫ x in a..b, (f x - q) ^ 2 = (∫ x in a..b, f x ^ 2) - 2 * q * I + q ^ 2 * (b - a) := by
    have : (fun x => (f x - q) ^ 2) = fun x => (f x ^ 2 - 2 * q * f x) + q ^ 2 := by
      ext x; ring
    rw [this, intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at hnn
  have hq : q * (b - a) = I := by simp only [q]; field_simp [(sub_pos.2 h).ne']
  have hba : 0 < b - a := sub_pos.2 h
  nlinarith [mul_le_mul_of_nonneg_left hnn hba.le]

end BQ4_FS

namespace BQ4_FS
open BramsonQueueing.FIFOKelly
variable {K J : ℕ}

def Dx (X : SixPaths K J) (k : Fin K) (t : ℝ) : ℝ := X.D (max t 0) k
def Yx (X : SixPaths K J) (j : Fin J) (t : ℝ) : ℝ := X.Y (max t 0) j
def Wx (X : SixPaths K J) (j : Fin J) (t : ℝ) : ℝ := X.W (max t 0) j
def Ax (X : SixPaths K J) (k : Fin K) (t : ℝ) : ℝ := X.A (max t 0) k
def phi (X : SixPaths K J) (j : Fin J) (t : ℝ) : ℝ := t + Wx X j t
noncomputable def LA (p : Parameters K J) (k : Fin K) : ℝ :=
  p.data.lam k + ∑ l, p.data.P l k / p.data.m l
noncomputable def LW (p : Parameters K J) : ℝ := ∑ k, p.data.m k * LA p k

lemma LA_nonneg (p : Parameters K J) (k : Fin K) : 0 ≤ LA p k :=
  add_nonneg (p.data.lam_nonneg k) (Finset.sum_nonneg fun l _ =>
    div_nonneg (p.data.P_nonneg _ _) (p.data.m_pos l).le)

lemma LW_nonneg (p : Parameters K J) : 0 ≤ LW p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (p.data.m_pos k).le (LA_nonneg p k)

section Inc
variable (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X)
include hX

lemma station_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (j : Fin J) :
    (∑ l, if p.data.p l = j then X.T t l - X.T s l else 0) + (X.Y t j - X.Y s j) = t - s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTY, -, -⟩ := hX
  have h1 := hTY t (hs.trans hst) j
  have h2 := hTY s hs j
  have : (∑ l, if p.data.p l = j then X.T t l - X.T s l else 0) =
      (∑ l, if p.data.p l = j then X.T t l else 0) - (∑ l, if p.data.p l = j then X.T s l else 0) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [this]; linarith

lemma T_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin K) :
    0 ≤ X.T t k - X.T s k ∧ X.T t k - X.T s k ≤ t - s := by
  have hS := station_inc p X hX hs hst (p.data.p k)
  obtain ⟨-, -, -, -, -, -, -, -, hTi, hYi, -⟩ := hX
  have hmono : ∀ l, 0 ≤ X.T t l - X.T s l := fun l =>
    sub_nonneg.2 (hTi l (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst)
  have hY : 0 ≤ X.Y t (p.data.p k) - X.Y s (p.data.p k) :=
    sub_nonneg.2 (hYi _ (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst)
  refine ⟨hmono k, ?_⟩
  have : (if p.data.p k = p.data.p k then X.T t k - X.T s k else 0) ≤
      ∑ l, (if p.data.p l = p.data.p k then X.T t l - X.T s l else 0) :=
    Finset.single_le_sum (f := fun l => if p.data.p l = p.data.p k then X.T t l - X.T s l
      else 0) (fun l _ => by split_ifs; exact hmono l; exact le_refl 0) (Finset.mem_univ k)
  rw [if_pos rfl] at this
  linarith

lemma Y_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (j : Fin J) :
    0 ≤ X.Y t j - X.Y s j ∧ X.Y t j - X.Y s j ≤ t - s := by
  have hS := station_inc p X hX hs hst j
  have hT : ∀ l, 0 ≤ X.T t l - X.T s l := fun l => (T_inc p X hX hs hst l).1
  obtain ⟨-, -, -, -, -, -, -, -, -, hYi, -⟩ := hX
  have hY : 0 ≤ X.Y t j - X.Y s j :=
    sub_nonneg.2 (hYi _ (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst)
  refine ⟨hY, ?_⟩
  have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
    show 0 ≤ (if p.data.p l = j then X.T t l - X.T s l else 0) by
      split_ifs; exact hT l; exact le_refl 0
  linarith

lemma D_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin K) :
    0 ≤ X.D t k - X.D s k ∧ X.D t k - X.D s k ≤ (t - s) / p.data.m k := by
  have hT := T_inc p X hX hs hst k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTD⟩ := hX
  rw [hTD t (hs.trans hst) k, hTD s hs k] at hT
  have hm := p.data.m_pos k
  constructor
  · nlinarith
  · rw [le_div_iff₀ hm]; nlinarith

lemma A_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin K) :
    0 ≤ X.A t k - X.A s k ∧ X.A t k - X.A s k ≤ LA p k * (t - s) := by
  have hD := fun l => D_inc p X hX hs hst l
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAeq, -⟩ := hX
  have e : X.A t k - X.A s k = p.data.lam k * (t - s) +
      ∑ l, p.data.P l k * (X.D t l - X.D s l) := by
    rw [hAeq t (hs.trans hst) k, hAeq s hs k]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  have hts : 0 ≤ t - s := by linarith
  constructor
  · exact add_nonneg (mul_nonneg (p.data.lam_nonneg k) hts)
      (Finset.sum_nonneg fun l _ => mul_nonneg (p.data.P_nonneg _ _) (hD l).1)
  · unfold LA
    rw [add_mul, Finset.sum_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_)
    have := (hD l).2
    have hP := p.data.P_nonneg l k
    calc p.data.P l k * (X.D t l - X.D s l) ≤ p.data.P l k * ((t - s) / p.data.m l) :=
          mul_le_mul_of_nonneg_left this hP
      _ = p.data.P l k / p.data.m l * (t - s) := by ring

lemma W_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (j : Fin J) :
    -(t - s) ≤ X.W t j - X.W s j ∧ X.W t j - X.W s j ≤ LW p * (t - s) := by
  have hS := station_inc p X hX hs hst j
  have hT : ∀ l, 0 ≤ X.T t l - X.T s l := fun l => (T_inc p X hX hs hst l).1
  have hA := fun l => A_inc p X hX hs hst l
  have hYd := (Y_inc p X hX hs hst j).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWeq, -⟩ := hX
  have e : X.W t j - X.W s j = ∑ k, if p.data.p k = j then
      p.data.m k * (X.A t k - X.A s k) - (X.T t k - X.T s k) else 0 := by
    rw [hWeq t (hs.trans hst) j, hWeq s hs j, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [e]
  constructor
  · have : -(∑ l, if p.data.p l = j then X.T t l - X.T s l else 0) ≤
        ∑ k, if p.data.p k = j then p.data.m k * (X.A t k - X.A s k) - (X.T t k - X.T s k)
          else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · have := mul_nonneg (p.data.m_pos k).le (hA k).1; linarith
      · simp
    linarith
  · unfold LW; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hA k).2 (p.data.m_pos k).le
    have h2 := hT k
    have h3 : 0 ≤ p.data.m k * LA p k * (t - s) :=
      mul_nonneg (mul_nonneg (p.data.m_pos k).le (LA_nonneg p k)) (by linarith)
    split_ifs
    · nlinarith
    · exact h3

lemma lipD (k : Fin K) : LipschitzWith (Real.toNNReal (1 / p.data.m k)) (Dx X k) := by
  refine ext_lip (fun t => X.D t k) _ fun s t hs hst => ?_
  rw [Real.coe_toNNReal _ (one_div_pos.2 (p.data.m_pos k)).le]
  have := D_inc p X hX hs hst k
  rw [abs_of_nonneg this.1]; calc _ ≤ (t - s) / p.data.m k := this.2
    _ = _ := by ring

lemma lipY (j : Fin J) : LipschitzWith (Real.toNNReal 1) (Yx X j) := by
  refine ext_lip (fun t => X.Y t j) _ fun s t hs hst => ?_
  rw [Real.coe_toNNReal _ zero_le_one, one_mul]
  have := Y_inc p X hX hs hst j
  rw [abs_of_nonneg this.1]; exact this.2

lemma lipW (j : Fin J) : LipschitzWith (Real.toNNReal (1 + LW p)) (Wx X j) := by
  refine ext_lip (fun t => X.W t j) _ fun s t hs hst => ?_
  rw [Real.coe_toNNReal _ (by have := LW_nonneg p; linarith)]
  have := W_inc p X hX hs hst j
  have h0 : 0 ≤ t - s := by linarith
  have := LW_nonneg p
  rw [abs_le]; constructor <;> nlinarith

lemma lipphi (j : Fin J) :
    LipschitzWith (1 + Real.toNNReal (1 + LW p)) (phi X j) :=
  LipschitzWith.id.add (lipW p X hX j)

lemma mono_phi (j : Fin J) : Monotone (phi X j) := by
  intro s t hst
  unfold phi Wx
  have h1 := W_inc p X hX (le_max_right s 0) (max_le_max_right 0 hst) j
  have h2 : max t 0 - max s 0 ≤ t - s := by
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht <;>
      simp [*] <;> linarith
  linarith [h1.1]

lemma mono_Dx (k : Fin K) : Monotone (Dx X k) := by
  intro s t hst
  have := (D_inc p X hX (le_max_right s 0) (max_le_max_right 0 hst) k).1
  unfold Dx; linarith

lemma mono_Yx (j : Fin J) : Monotone (Yx X j) := by
  intro s t hst
  have := (Y_inc p X hX (le_max_right s 0) (max_le_max_right 0 hst) j).1
  unfold Yx; linarith

lemma dD_nonneg (k : Fin K) (r : ℝ) : 0 ≤ deriv (Dx X k) r := (mono_Dx p X hX k).deriv_nonneg

lemma dD_le (k : Fin K) (r : ℝ) : deriv (Dx X k) r ≤ 1 / p.data.m k := by
  have := norm_deriv_le_of_lipschitz (x₀ := r) (lipD p X hX k)
  rw [Real.coe_toNNReal _ (one_div_pos.2 (p.data.m_pos k)).le, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma dW_bound (j : Fin J) (r : ℝ) : |deriv (Wx X j) r| ≤ 1 + LW p := by
  have := norm_deriv_le_of_lipschitz (x₀ := r) (lipW p X hX j)
  rwa [Real.coe_toNNReal _ (by have := LW_nonneg p; linarith), Real.norm_eq_abs] at this

lemma dphi_bound (j : Fin J) (r : ℝ) : |deriv (phi X j) r| ≤ 1 + (1 + LW p) := by
  have := norm_deriv_le_of_lipschitz (x₀ := r) (lipphi p X hX j)
  rwa [NNReal.coe_add, Real.coe_toNNReal _ (by have := LW_nonneg p; linarith),
    Real.norm_eq_abs, NNReal.coe_one] at this

end Inc
end BQ4_FS

namespace BQ4_FS
open BramsonQueueing.FIFOKelly
variable {K J : ℕ}

section GP
variable (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X)
include hX

lemma hasDeriv_A {s : ℝ} (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s) (k : Fin K) :
    HasDerivAt (Ax X k) (aa p (fun l => deriv (Dx X l) s) k) s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAeq, -⟩ := hX
  have h1 : HasDerivAt (fun t => p.data.lam k * t + ∑ l, p.data.P l k * Dx X l t)
      (p.data.lam k * 1 + ∑ l, p.data.P l k * deriv (Dx X l) s) s :=
    ((hasDerivAt_id s).const_mul _).add
      (HasDerivAt.fun_sum fun l _ => (hD l).hasDerivAt.const_mul _)
  rw [mul_one] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  simp only [Ax, Dx, max_eq_left ht.le]
  exact hAeq t ht.le k

lemma hasDeriv_W {s : ℝ} (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s) (j : Fin J) :
    HasDerivAt (Wx X j) (ww p (fun l => deriv (Dx X l) s) j) s := by
  have hA := hasDeriv_A p X hX hs hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWeq, -, -, hTD⟩ := hX
  have h1 : HasDerivAt (fun t => ∑ k, if p.data.p k = j then
        p.data.m k * (X.Z 0 k + Ax X k t) - p.data.m k * Dx X k t else 0)
      (ww p (fun l => deriv (Dx X l) s) j) s := by
    unfold ww
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases h : p.data.p k = j
    · have := (((hA k).const_add (X.Z 0 k)).const_mul (p.data.m k)).sub
        ((hD k).hasDerivAt.const_mul (p.data.m k))
      refine (this.congr_deriv (by simp only [h, if_true]; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      simp only [h, if_true, Pi.sub_apply]
    · simp only [h, if_false]; exact hasDerivAt_const _ _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  simp only [Wx, Ax, Dx, max_eq_left ht.le]
  rw [hWeq t ht.le j]
  exact Finset.sum_congr rfl fun k _ => by rw [hTD t ht.le k]

lemma hasDeriv_phi {s : ℝ} (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s) (j : Fin J) :
    HasDerivAt (phi X j) (1 + ww p (fun l => deriv (Dx X l) s) j) s :=
  (hasDerivAt_id s).add (hasDeriv_W p X hX hs hD j)

lemma balance {s : ℝ} (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s)
    (hY : ∀ j, DifferentiableAt ℝ (Yx X j) s) (j : Fin J) :
    (∑ k, if p.data.p k = j then p.data.m k * deriv (Dx X k) s else 0) +
      deriv (Yx X j) s = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTY, -, hTD⟩ := hX
  have h1 : HasDerivAt (fun t => (∑ k, if p.data.p k = j then p.data.m k * Dx X k t else 0) +
      Yx X j t) ((∑ k, if p.data.p k = j then p.data.m k * deriv (Dx X k) s else 0) +
        deriv (Yx X j) s) s := by
    refine HasDerivAt.add (HasDerivAt.fun_sum fun k _ => ?_) (hY j).hasDerivAt
    by_cases h : p.data.p k = j
    · simp only [h, if_true]; exact (hD k).hasDerivAt.const_mul _
    · simp only [h, if_false]; exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun t => (∑ k, if p.data.p k = j then p.data.m k * Dx X k t else 0) +
      Yx X j t) 1 s := by
    refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    simp only [Yx, Dx, max_eq_left ht.le, id]
    have e : (∑ k, if p.data.p k = j then p.data.m k * X.D t k else 0) =
        ∑ k, if p.data.p k = j then X.T t k else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [hTD t ht.le k]
    rw [e]; exact hTY t ht.le j
  exact h1.unique h2

lemma complement {s : ℝ} (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s)
    (hY : ∀ j, DifferentiableAt ℝ (Yx X j) s) (j : Fin J) (hy : deriv (Yx X j) s ≠ 0) :
    ww p (fun l => deriv (Dx X l) s) j = 0 := by
  have hW := hasDeriv_W p X hX hs hD j
  have hWnn : ∀ t, 0 ≤ Wx X j t := fun t => hX.2.2.2.1 _ (le_max_right t 0) j
  have hW0 : X.W s j = 0 := by
    by_contra hne
    have hpos : 0 < Wx X j s := by
      have := hWnn s; simp only [Wx, max_eq_left hs.le] at this ⊢
      exact lt_of_le_of_ne this (Ne.symm hne)
    have hev := hW.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hconst : Yx X j =ᶠ[nhdsWithin s (Ici s)] fun _ => Yx X j s := by
      have : Ico s (s + ε) ∈ nhdsWithin s (Ici s) := Ico_mem_nhdsGE (by linarith)
      filter_upwards [this] with t ht
      have hmono := mono_Yx p X hX j ht.1
      by_contra hneq
      have hlt : Yx X j s < Yx X j t := lt_of_le_of_ne hmono (Ne.symm hneq)
      have hst := ht.1
      have ht0 : 0 < t := lt_of_lt_of_le hs hst
      simp only [Yx, max_eq_left hs.le, max_eq_left ht0.le] at hlt
      obtain ⟨r, hr, hWr⟩ := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j s t hs.le hst hlt
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hd : dist r s < ε := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2, ht.2]
      have := hball hd
      simp only [Wx, max_eq_left hr0.le] at this
      linarith
    have h1 : HasDerivWithinAt (Yx X j) (deriv (Yx X j) s) (Ici s) s :=
      (hY j).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (Yx X j) 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (Yx X j s)).congr_of_eventuallyEq hconst rfl
    exact hy ((uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2)
  have hmin : IsLocalMin (Wx X j) s := by
    refine Filter.Eventually.of_forall fun t => ?_
    have : Wx X j s = 0 := by simp only [Wx, max_eq_left hs.le]; exact hW0
    rw [this]; exact hWnn t
  exact hmin.hasDerivAt_eq_zero hW

lemma chain {s : ℝ} (hs : 0 < s) (hF : FIFO p X) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s)
    (k : Fin K) (hDk : DifferentiableAt ℝ (Dx X k) (phi X (p.data.p k) s)) :
    deriv (Dx X k) (phi X (p.data.p k) s) * (1 + ww p (fun l => deriv (Dx X l) s) (p.data.p k)) =
      aa p (fun l => deriv (Dx X l) s) k := by
  have h1 := hDk.hasDerivAt.comp s (hasDeriv_phi p X hX hs hD (p.data.p k))
  have h2 := (hasDeriv_A p X hX hs hD k).const_add (X.Z 0 k)
  have hWnn : ∀ t, 0 ≤ Wx X (p.data.p k) t := fun t => hX.2.2.2.1 _ (le_max_right t 0) _
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hs] with t ht
  have hphi : 0 ≤ phi X (p.data.p k) t := by unfold phi; linarith [hWnn t]
  simp only [Function.comp, Dx, max_eq_left hphi, Ax, max_eq_left ht.le]
  simp only [phi, Wx, max_eq_left ht.le]
  exact hF t ht.le k

end GP
end BQ4_FS

namespace BQ4_FS
open BramsonQueueing.FIFOKelly
variable {K J : ℕ}

lemma hh_cont (p : Parameters K J) (κ : ℝ) (k : Fin K) : Continuous (hh p κ k) := by
  unfold hh
  split_ifs with h
  · have e : (fun x => x * Real.log (x / arrivalRate p k)) =
        fun x => arrivalRate p k * ((x / arrivalRate p k) * Real.log (x / arrivalRate p k)) := by
      ext x; field_simp
    rw [e]
    exact (Real.continuous_mul_log.comp (continuous_id.div_const _)).const_mul _
  · exact continuous_const.mul continuous_id

lemma hh_bound (p : Parameters K J) (κ : ℝ) :
    ∃ G, 0 ≤ G ∧ ∀ k x, 0 ≤ x → x ≤ 1 / p.data.m k → |hh p κ k x| ≤ G := by
  have : ∀ k, ∃ C, ∀ x ∈ Icc (0:ℝ) (1 / p.data.m k), ‖hh p κ k x‖ ≤ C := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn (hh_cont p κ k).continuousOn
  choose C hC using this
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun k x h0 h1 => ?_⟩
  have := hC k x ⟨h0, h1⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun l _ => abs_nonneg (C l)) (Finset.mem_univ k)))

noncomputable def gk (p : Parameters K J) (X : SixPaths K J) (κ : ℝ) (k : Fin K) (r : ℝ) : ℝ :=
  hh p κ k (deriv (Dx X k) r)

noncomputable def integrand (p : Parameters K J) (X : SixPaths K J) (κ : ℝ) (s : ℝ) : ℝ :=
  ∑ k, (gk p X κ k s - deriv (phi X (p.data.p k)) s * gk p X κ k (phi X (p.data.p k) s))

noncomputable def Hf (p : Parameters K J) (X : SixPaths K J) (κ : ℝ) (t : ℝ) : ℝ :=
  ∑ k, ∫ r in t..phi X (p.data.p k) t, gk p X κ k r

lemma gk_meas (p : Parameters K J) (X : SixPaths K J) (κ : ℝ) (k : Fin K) :
    Measurable (gk p X κ k) :=
  (hh_cont p κ k).measurable.comp (measurable_deriv _)

section HH
variable (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X)
include hX

lemma gk_bound (κ : ℝ) {G : ℝ} (hG : ∀ k x, 0 ≤ x → x ≤ 1 / p.data.m k → |hh p κ k x| ≤ G)
    (k : Fin K) (r : ℝ) : |gk p X κ k r| ≤ G :=
  hG k _ (dD_nonneg p X hX k r) (dD_le p X hX k r)

lemma integrand_meas (κ : ℝ) : Measurable (integrand p X κ) := by
  unfold integrand
  refine Finset.measurable_sum _ fun k _ => (gk_meas p X κ k).sub ((measurable_deriv _).mul
    ((gk_meas p X κ k).comp (lipphi p X hX _).continuous.measurable))

lemma integrand_bound (κ : ℝ) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ k x, 0 ≤ x → x ≤ 1 / p.data.m k → |hh p κ k x| ≤ G) (s : ℝ) :
    |integrand p X κ s| ≤ ∑ _k : Fin K, (G + (1 + (1 + LW p)) * G) := by
  unfold integrand
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 := gk_bound p X hX κ hG k s
  have h2 := gk_bound p X hX κ hG k (phi X (p.data.p k) s)
  have h3 := dphi_bound p X hX (p.data.p k) s
  calc |gk p X κ k s - deriv (phi X (p.data.p k)) s * gk p X κ k (phi X (p.data.p k) s)|
      ≤ |gk p X κ k s| + |deriv (phi X (p.data.p k)) s| * |gk p X κ k (phi X (p.data.p k) s)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ G + (1 + (1 + LW p)) * G := by
        have := LW_nonneg p
        have := abs_nonneg (gk p X κ k (phi X (p.data.p k) s))
        have := abs_nonneg (deriv (phi X (p.data.p k)) s)
        nlinarith

lemma good_ineq (hF : FIFO p X) (hk : KellyType p) (κ : ℝ) (hκ : kap0 p ≤ κ) {s : ℝ}
    (hs : 0 < s) (hD : ∀ l, DifferentiableAt ℝ (Dx X l) s)
    (hY : ∀ j, DifferentiableAt ℝ (Yx X j) s)
    (hN : ∀ k, deriv (phi X (p.data.p k)) s = 0 ∨
      DifferentiableAt ℝ (Dx X k) (phi X (p.data.p k) s)) :
    cpw p * ∑ j, (deriv (Wx X j) s) ^ 2 ≤ integrand p X κ s := by
  have hWd : ∀ j, deriv (Wx X j) s = ww p (fun l => deriv (Dx X l) s) j :=
    fun j => (hasDeriv_W p X hX hs hD j).deriv
  have hφd : ∀ j, deriv (phi X j) s = 1 + ww p (fun l => deriv (Dx X l) s) j :=
    fun j => (hasDeriv_phi p X hX hs hD j).deriv
  have key := pw p hk κ hκ (fun l => deriv (Dx X l) s) (fun j => deriv (Yx X j) s)
    (fun l => dD_nonneg p X hX l s) (fun j => (mono_Yx p X hX j).deriv_nonneg)
    (balance p X hX hs hD hY) (fun j hj => complement p X hX hs hD hY j hj)
  simp_rw [hWd]
  refine key.trans (le_of_eq ?_)
  unfold integrand gk
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hφd]
  congr 1
  by_cases hu : 1 + ww p (fun l => deriv (Dx X l) s) (p.data.p k) = 0
  · rw [hu, zero_mul, zero_mul]
  · have hdiff : DifferentiableAt ℝ (Dx X k) (phi X (p.data.p k) s) := by
      rcases hN k with h | h
      · rw [hφd] at h; exact absurd h hu
      · exact h
    have hc := chain p X hX hs hF hD k hdiff
    have : deriv (Dx X k) (phi X (p.data.p k) s) =
        aa p (fun l => deriv (Dx X l) s) k / (1 + ww p (fun l => deriv (Dx X l) s) (p.data.p k)) := by
      rw [← hc]; field_simp
    rw [this]

lemma ae_good (hF : FIFO p X) (hk : KellyType p) (κ : ℝ) (hκ : kap0 p ≤ κ) :
    ∀ᵐ s, 0 < s → cpw p * ∑ j, (deriv (Wx X j) s) ^ 2 ≤ integrand p X κ s := by
  have h1 : ∀ᵐ s, ∀ l, DifferentiableAt ℝ (Dx X l) s :=
    ae_all_iff.2 fun l => (lipD p X hX l).ae_differentiableAt_real
  have h2 : ∀ᵐ s, ∀ j, DifferentiableAt ℝ (Yx X j) s :=
    ae_all_iff.2 fun j => (lipY p X hX j).ae_differentiableAt_real
  have h3 : ∀ᵐ s, ∀ k, deriv (phi X (p.data.p k)) s = 0 ∨
      phi X (p.data.p k) s ∉ {x | DifferentiableAt ℝ (Dx X k) x}ᶜ :=
    ae_all_iff.2 fun k => cv_null (lipphi p X hX _) (mono_phi p X hX _)
      (measurableSet_of_differentiableAt ℝ (Dx X k)).compl (nondiff_null (lipD p X hX k))
  filter_upwards [h1, h2, h3] with s hD hY hN hs
  refine good_ineq p X hX hF hk κ hκ hs hD hY fun k => ?_
  rcases hN k with h | h
  · left; exact h
  · right; simpa using h

lemma H_dec (hF : FIFO p X) (hk : KellyType p) (κ : ℝ) (hκ : kap0 p ≤ κ) {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') :
    ∫ s in t..t', cpw p * ∑ j, (deriv (Wx X j) s) ^ 2 ≤ Hf p X κ t - Hf p X κ t' := by
  obtain ⟨G, hG0, hG⟩ := hh_bound p κ
  have gii : ∀ k a b, IntervalIntegrable (gk p X κ k) MeasureTheory.volume a b :=
    fun k a b => ii_of_bound (gk_meas p X κ k) (gk_bound p X hX κ hG k) a b
  have e1 : Hf p X κ t - Hf p X κ t' = ∫ s in t..t', integrand p X κ s := by
    unfold Hf integrand
    rw [← Finset.sum_sub_distrib]
    have hii : ∀ k, IntervalIntegrable (fun s => deriv (phi X (p.data.p k)) s *
        gk p X κ k (phi X (p.data.p k) s)) MeasureTheory.volume t t' := by
      intro k
      refine ii_of_bound ((measurable_deriv _).mul
        ((gk_meas p X κ k).comp (lipphi p X hX _).continuous.measurable))
        (C := (1 + (1 + LW p)) * G) (fun s => ?_) t t'
      show |deriv (phi X (p.data.p k)) s * gk p X κ k (phi X (p.data.p k) s)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (dphi_bound p X hX _ s) (gk_bound p X hX κ hG k _) (abs_nonneg _)
        (by have := LW_nonneg p; linarith)
    rw [intervalIntegral.integral_finsetSum fun k _ => (gii k t t').sub (hii k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_interval_sub_interval_comm (gii k _ _) (gii k _ _) (gii k _ _),
      cv_formula (lipphi p X hX _) (mono_phi p X hX _) _ htt,
      intervalIntegral.integral_sub (gii k t t') (hii k)]
  rw [e1]
  obtain ⟨G', hG'0, hG'⟩ := hh_bound p κ
  refine intervalIntegral.integral_mono_ae_restrict htt ?_ ?_ ?_
  · refine ii_of_bound (((Finset.measurable_sum _ fun j _ =>
      ((measurable_deriv _).pow_const 2))).const_mul _)
      (C := cpw p * ∑ _j : Fin J, (1 + LW p) ^ 2) (fun s => ?_) t t'
    have hc := cpw_pos p
    rw [abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (dW_bound p X hX j s) 2
  · exact ii_of_bound (integrand_meas p X hX κ) (integrand_bound p X hX κ hG0 hG) t t'
  · have h0 : ∀ᵐ (s : ℝ), s ≠ 0 :=
      ae_iff.2 (measure_mono_null (fun x (hx : ¬ x ≠ 0) => (not_not.1 hx : x = 0))
        (measure_singleton (0:ℝ)))
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [ae_good p X hX hF hk κ hκ, h0] with s hs hs0 hsI
    exact hs (lt_of_le_of_ne (ht.trans hsI.1) (Ne.symm hs0))

end HH
end BQ4_FS

namespace BQ4_FS
open BramsonQueueing.FIFOKelly
variable {K J : ℕ}

noncomputable def clow (p : Parameters K J) : ℝ :=
  1 / (1 + ∑ j, 1 / (-Real.log (load p j)))

lemma load_eq (p : Parameters K J) (hk : KellyType p) (j : Fin J) :
    load p j = Mst p j * ∑ k, (if p.data.p k = j then arrivalRate p k else 0) := by
  unfold load; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [m_eq_Mst p hk k, h]
  · ring

lemma load_nonneg (p : Parameters K J) (j : Fin J) : 0 ≤ load p j := by
  unfold load; exact Finset.sum_nonneg fun k _ => by
    split_ifs; exact mul_nonneg (p.data.m_pos k).le (lam_nonneg p k); exact le_refl 0

lemma load_pos (p : Parameters K J) (k : Fin K) (hk : 0 < arrivalRate p k) :
    0 < load p (p.data.p k) := by
  unfold load
  have : p.data.m k * arrivalRate p k ≤ ∑ l, (if p.data.p l = p.data.p k then
      p.data.m l * arrivalRate p l else 0) := by
    have h := Finset.single_le_sum (f := fun l => if p.data.p l = p.data.p k then
      p.data.m l * arrivalRate p l else 0) (fun l _ => by
        split_ifs; exact mul_nonneg (p.data.m_pos l).le (lam_nonneg p l); exact le_refl 0)
      (Finset.mem_univ k)
    simpa using h
  have := mul_pos (p.data.m_pos k) hk
  linarith

lemma neglog_nonneg (p : Parameters K J) (hs : Subcritical p) (j : Fin J) :
    0 ≤ -Real.log (load p j) := by
  have := Real.log_nonpos (load_nonneg p j) (hs j).le; linarith

lemma clow_pos (p : Parameters K J) (hs : Subcritical p) : 0 < clow p := by
  unfold clow
  have : 0 ≤ ∑ j, 1 / (-Real.log (load p j)) :=
    Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (neglog_nonneg p hs j)
  positivity

lemma clow_le_one (p : Parameters K J) (hs : Subcritical p) : clow p ≤ 1 := by
  unfold clow
  have : 0 ≤ ∑ j, 1 / (-Real.log (load p j)) :=
    Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (neglog_nonneg p hs j)
  rw [div_le_one (by positivity)]; linarith

lemma clow_le (p : Parameters K J) (hs : Subcritical p) (k : Fin K) (hk : 0 < arrivalRate p k) :
    clow p ≤ -Real.log (load p (p.data.p k)) := by
  have hρ := load_pos p k hk
  have hx : 0 < -Real.log (load p (p.data.p k)) := by
    have := Real.log_neg hρ (hs _); linarith
  have h1 : 1 / (-Real.log (load p (p.data.p k))) ≤ ∑ j, 1 / (-Real.log (load p j)) :=
    Finset.single_le_sum (f := fun j => 1 / (-Real.log (load p j)))
      (fun j _ => div_nonneg zero_le_one (neglog_nonneg p hs j)) (Finset.mem_univ _)
  unfold clow
  rw [div_le_iff₀ (by have := (one_div_pos.2 hx).le; linarith)]
  have : (-Real.log (load p (p.data.p k))) * (1 / (-Real.log (load p (p.data.p k)))) = 1 :=
    mul_one_div_cancel hx.ne'
  nlinarith

section HL
variable (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X)
include hX

lemma W_kelly (hk : KellyType p) {t : ℝ} (ht : 0 ≤ t) (j : Fin J) :
    X.W t j = Mst p j * ∑ k, (if p.data.p k = j then X.Z t k else 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hZeq, hWeq, -, -, hTD⟩ := hX
  rw [hWeq t ht j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [hTD t ht k, hZeq t ht k, m_eq_Mst p hk k, h]; ring
  · ring

lemma Z_nonneg {t : ℝ} (ht : 0 ≤ t) (k : Fin K) : 0 ≤ X.Z t k := hX.2.2.2.2.2.1 t ht k

lemma W_nonneg {t : ℝ} (ht : 0 ≤ t) (j : Fin J) : 0 ≤ X.W t j := hX.2.2.2.1 t ht j

lemma sumZ_eq (hk : KellyType p) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k, X.Z t k = ∑ j, X.W t j / Mst p j := by
  rw [fiber_sum p]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W_kelly p X hX hk ht j]; field_simp [(Mst_pos p j).ne']

lemma W_le_sumZ (hk : KellyType p) {t : ℝ} (ht : 0 ≤ t) (j : Fin J) :
    X.W t j ≤ mmax p * ∑ k, X.Z t k := by
  rw [W_kelly p X hX hk ht j]
  have h1 : ∑ k, (if p.data.p k = j then X.Z t k else 0) ≤ ∑ k, X.Z t k :=
    Finset.sum_le_sum fun k _ => by split_ifs; exact le_refl _; exact Z_nonneg p X hX ht k
  have h2 : 0 ≤ ∑ k, (if p.data.p k = j then X.Z t k else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs; exact Z_nonneg p X hX ht k; exact le_refl _
  exact mul_le_mul (Mst_le p j) h1 h2 (mmax_pos p).le

lemma intD (hF : FIFO p X) {t : ℝ} (ht : 0 ≤ t) (k : Fin K) :
    ∫ r in t..phi X (p.data.p k) t, deriv (Dx X k) r = X.Z t k := by
  rw [ftc_lip (lipD p X hX k)]
  have hW := W_nonneg p X hX ht (p.data.p k)
  have hphi : phi X (p.data.p k) t = t + X.W t (p.data.p k) := by
    simp only [phi, Wx, max_eq_left ht]
  rw [hphi]
  simp only [Dx, max_eq_left ht, max_eq_left (show 0 ≤ t + X.W t (p.data.p k) by linarith)]
  rw [hF t ht k, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht k]

lemma phi_sub {t : ℝ} (ht : 0 ≤ t) (j : Fin J) : phi X j t - t = X.W t j := by
  simp only [phi, Wx, max_eq_left ht]; ring

lemma lamW_bound (hk : KellyType p) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k, (if 0 < arrivalRate p k then
      arrivalRate p k / load p (p.data.p k) * X.W t (p.data.p k) else 0) ≤ ∑ k, X.Z t k := by
  have hterm : ∀ k, 0 ≤ arrivalRate p k / load p (p.data.p k) * X.W t (p.data.p k) := fun k =>
    mul_nonneg (div_nonneg (lam_nonneg p k) (load_nonneg p _)) (W_nonneg p X hX ht _)
  calc _ ≤ ∑ k, arrivalRate p k / load p (p.data.p k) * X.W t (p.data.p k) :=
        Finset.sum_le_sum fun k _ => by split_ifs; exact le_refl _; exact hterm k
    _ = ∑ j, (X.W t j / load p j) * ∑ k, (if p.data.p k = j then arrivalRate p k else 0) := by
        rw [fiber_sum p]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rw [h]; ring
        · ring
    _ ≤ ∑ j, X.W t j / Mst p j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hM := Mst_pos p j
        have hL : ∑ k, (if p.data.p k = j then arrivalRate p k else 0) = load p j / Mst p j := by
          rw [load_eq p hk j]; field_simp
        rw [hL]
        have hWj := W_nonneg p X hX ht j
        rcases eq_or_lt_of_le (load_nonneg p j) with h0 | h0
        · rw [← h0]; simp; positivity
        · rw [show X.W t j / load p j * (load p j / Mst p j) = X.W t j / Mst p j by
            field_simp]
    _ = ∑ k, X.Z t k := (sumZ_eq p X hX hk ht).symm

lemma H_lower (hF : FIFO p X) (hk : KellyType p) (hs : Subcritical p) (κ : ℝ) (hκ : kap0 p ≤ κ)
    {t : ℝ} (ht : 0 ≤ t) : clow p * ∑ k, X.Z t k ≤ Hf p X κ t := by
  obtain ⟨G, hG0, hG⟩ := hh_bound p κ
  have hDii : ∀ k a b, IntervalIntegrable (deriv (Dx X k)) MeasureTheory.volume a b :=
    fun k a b => ii_of_bound (measurable_deriv _) (C := 1 / p.data.m k)
      (fun r => by rw [abs_of_nonneg (dD_nonneg p X hX k r)]; exact dD_le p X hX k r) a b
  have hgii : ∀ k a b, IntervalIntegrable (gk p X κ k) MeasureTheory.volume a b :=
    fun k a b => ii_of_bound (gk_meas p X κ k) (gk_bound p X hX κ hG k) a b
  have hκ2 : 2 ≤ κ * mmin p := by
    have hm := mmin_pos p
    have : 2 / mmin p ≤ κ := by
      unfold kap0 at hκ
      have : 0 ≤ (1 + C1 p + Bw p) / mmin p := by
        have := C1_nonneg p; have := Bw_nonneg p; positivity
      linarith
    rwa [div_le_iff₀ hm] at this
  have hper : ∀ k, (clow p * X.Z t k + X.Z t k - (if 0 < arrivalRate p k then
      arrivalRate p k / load p (p.data.p k) * X.W t (p.data.p k) else 0)) ≤
      ∫ r in t..phi X (p.data.p k) t, gk p X κ k r := by
    intro k
    have hle : t ≤ phi X (p.data.p k) t := by
      have := phi_sub p X hX ht (p.data.p k); have := W_nonneg p X hX ht (p.data.p k); linarith
    have hZ := Z_nonneg p X hX ht k
    have hcl := clow_le_one p hs
    by_cases hpos : 0 < arrivalRate p k
    · rw [if_pos hpos]
      set ρ := load p (p.data.p k)
      have hρ : 0 < ρ := load_pos p k hpos
      have hlin : ∀ r, (1 - Real.log ρ) * deriv (Dx X k) r - arrivalRate p k / ρ ≤ gk p X κ k r := by
        intro r
        have := pt_ineq (dD_nonneg p X hX k r) (lam_nonneg p k) (fun h => by linarith)
          (inv_pos.2 hρ)
        rw [Real.log_inv] at this
        unfold gk hh; rw [if_pos hpos]
        have e : arrivalRate p k * ρ⁻¹ = arrivalRate p k / ρ := by ring
        linarith
      have hint := intervalIntegral.integral_mono_on hle
        (((hDii k _ _).const_mul (1 - Real.log ρ)).sub intervalIntegrable_const) (hgii k _ _)
        (fun r _ => hlin r)
      rw [intervalIntegral.integral_sub ((hDii k _ _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intD p X hX hF ht k, intervalIntegral.integral_const,
        smul_eq_mul, phi_sub p X hX ht] at hint
      have hc := clow_le p hs k hpos
      have : clow p * X.Z t k ≤ -Real.log ρ * X.Z t k := mul_le_mul_of_nonneg_right hc hZ
      have e2 : X.W t (p.data.p k) * (arrivalRate p k / ρ) =
          arrivalRate p k / ρ * X.W t (p.data.p k) := by ring
      linarith
    · rw [if_neg hpos, sub_zero]
      have e : (fun r => gk p X κ k r) = fun r => κ * om p k * deriv (Dx X k) r := by
        ext r; unfold gk hh; rw [if_neg hpos]
      rw [e, intervalIntegral.integral_const_mul, intD p X hX hF ht k]
      have h1 : 2 ≤ κ * om p k := by
        have := mmin_le p k; have := m_le_om p k
        have hκ0 : 0 ≤ κ := (kap0_nonneg p).trans hκ
        nlinarith
      nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hper k
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have := lamW_bound p X hX hk ht
  unfold Hf
  linarith

lemma H_upper (hk : KellyType p) (κ : ℝ) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ k x, 0 ≤ x → x ≤ 1 / p.data.m k → |hh p κ k x| ≤ G) {t : ℝ} (ht : 0 ≤ t) :
    Hf p X κ t ≤ (K : ℝ) * G * mmax p * ∑ k, X.Z t k := by
  unfold Hf
  have hper : ∀ k, ∫ r in t..phi X (p.data.p k) t, gk p X κ k r ≤ G * mmax p * ∑ k, X.Z t k := by
    intro k
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t)
      (b := phi X (p.data.p k) t) (C := G) (f := gk p X κ k)
      (fun x _ => by rw [Real.norm_eq_abs]; exact gk_bound p X hX κ hG k x)
    rw [Real.norm_eq_abs, phi_sub p X hX ht, abs_of_nonneg (W_nonneg p X hX ht _)] at h1
    have h2 := W_le_sumZ p X hX hk ht (p.data.p k)
    calc _ ≤ |∫ r in t..phi X (p.data.p k) t, gk p X κ k r| := le_abs_self _
      _ ≤ G * X.W t (p.data.p k) := h1
      _ ≤ G * (mmax p * ∑ k, X.Z t k) := mul_le_mul_of_nonneg_left h2 hG0
      _ = _ := by ring
  calc _ ≤ ∑ _k : Fin K, G * mmax p * ∑ k, X.Z t k := Finset.sum_le_sum fun k _ => hper k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end HL
end BQ4_FS

namespace BQ4_FS

lemma geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq (by linarith) n]
  have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
  have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma endgame {J : ℕ} (H Wm : ℝ → ℝ) (W : Fin J → ℝ → ℝ) (a1 a2 c c2 : ℝ)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hc : 0 < c) (hc2 : 0 < c2)
    (hWm0 : ∀ t, 0 ≤ t → 0 ≤ Wm t)
    (hWmax : ∀ t, 0 ≤ t → 0 < Wm t → ∃ j, W j t = Wm t)
    (hlow : ∀ t, 0 ≤ t → a1 * Wm t ≤ H t)
    (hup : ∀ t, 0 ≤ t → H t ≤ a2 * Wm t)
    (hmono : ∀ t t', 0 ≤ t → t ≤ t' → H t' ≤ H t)
    (hdec : ∀ t t' j, 0 ≤ t → t < t' → c * (W j t' - W j t) ^ 2 ≤ (t' - t) * (H t - H t'))
    (hemp : ∀ t, 0 ≤ t → ∀ j, 0 < Wm t → ∃ r, 0 ≤ r ∧ r ≤ 2 * c2 * Wm t ∧ W j (t + r) = 0) :
    ∀ s, (2 * c2 / a1) * ((a2 + c / (2 * c2)) / (c / (2 * c2))) * H 0 ≤ s → Wm s = 0 := by
  set γ := c / (2 * c2) with hγ
  set β := 2 * c2 with hβ
  set A2 := a2 + γ with hA2
  have hγ0 : 0 < γ := by positivity
  have hβ0 : 0 < β := by positivity
  have hA20 : 0 < A2 := by positivity
  set q := 1 - γ / A2 with hq
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, div_le_one hA20]; linarith
  have hq1 : q < 1 := by rw [hq]; have := div_pos hγ0 hA20; linarith
  have hH0 : ∀ t, 0 ≤ t → 0 ≤ H t :=
    fun t ht => (mul_nonneg ha1.le (hWm0 t ht)).trans (hlow t ht)
  have step : ∀ t, 0 ≤ t → H (t + β * Wm t) ≤ q * H t := by
    intro t ht
    rcases eq_or_lt_of_le (hWm0 t ht) with h0 | hpos
    · rw [← h0, mul_zero, add_zero]
      have h1 : H t ≤ 0 := by have := hup t ht; rw [← h0, mul_zero] at this; exact this
      have h2 : H t = 0 := le_antisymm h1 (hH0 t ht)
      rw [h2, mul_zero]
    · obtain ⟨j, hj⟩ := hWmax t ht hpos
      obtain ⟨r, hr0, hrle, hrW⟩ := hemp t ht j hpos
      have hrpos : 0 < r := by
        rcases eq_or_lt_of_le hr0 with h | h
        · rw [← h, add_zero, hj] at hrW; linarith
        · exact h
      have hd := hdec t (t + r) j ht (by linarith)
      rw [hrW, hj, add_sub_cancel_left] at hd
      have hm1 := hmono t (t + r) ht (by linarith)
      have hm2 := hmono (t + r) (t + β * Wm t) (by linarith) (by linarith)
      have hΔ : 0 ≤ H t - H (t + r) := by linarith
      have h1 : c * Wm t ^ 2 ≤ β * Wm t * (H t - H (t + r)) := by
        have : (0 - Wm t) ^ 2 = Wm t ^ 2 := by ring
        rw [this] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right hrle hΔ)
      have h2 : c * Wm t ≤ β * (H t - H (t + r)) := by
        have : Wm t * (c * Wm t) ≤ Wm t * (β * (H t - H (t + r))) := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      have h3 : γ * Wm t ≤ H t - H (t + r) := by
        rw [hγ, div_mul_eq_mul_div, div_le_iff₀ hβ0]; linarith
      have h4 : H t ≤ A2 * Wm t := by
        have := hup t ht; nlinarith
      have h5 : γ / A2 * H t ≤ γ * Wm t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hA20]; nlinarith
      have : H (t + β * Wm t) ≤ H t - γ * Wm t := by linarith
      have e : q * H t = H t - γ / A2 * H t := by rw [hq]; ring
      rw [e]; linarith
  let ts : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) 0 (fun _ t => t + β * Wm t) n
  have tsS : ∀ n, ts (n + 1) = ts n + β * Wm (ts n) := fun n => rfl
  have claim : ∀ n, 0 ≤ ts n ∧ H (ts n) ≤ q ^ n * H 0 ∧
      ts n ≤ β / a1 * H 0 * ∑ i ∈ Finset.range n, q ^ i := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, by simp [ts], by simp [ts]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hw := hWm0 _ h1
      refine ⟨by rw [tsS]; positivity, ?_, ?_⟩
      · rw [tsS, pow_succ]
        calc H (ts n + β * Wm (ts n)) ≤ q * H (ts n) := step _ h1
          _ ≤ q * (q ^ n * H 0) := mul_le_mul_of_nonneg_left h2 hq0
          _ = _ := by ring
      · rw [tsS, Finset.sum_range_succ, mul_add]
        have hl := hlow _ h1
        have : β * Wm (ts n) ≤ β / a1 * H 0 * q ^ n := by
          have : Wm (ts n) ≤ q ^ n * H 0 / a1 := by
            rw [le_div_iff₀ ha1]; linarith
          calc β * Wm (ts n) ≤ β * (q ^ n * H 0 / a1) := mul_le_mul_of_nonneg_left this hβ0.le
            _ = _ := by ring
        linarith
  intro s hs
  have hH00 := hH0 0 le_rfl
  have hT : ∀ n, ts n ≤ s := by
    intro n
    have h3 := (claim n).2.2
    have hg := geom_le hq0 hq1 n
    have e : 1 / (1 - q) = A2 / γ := by
      rw [hq, sub_sub_cancel, one_div_div]
    rw [e] at hg
    have : β / a1 * H 0 * ∑ i ∈ Finset.range n, q ^ i ≤ β / a1 * H 0 * (A2 / γ) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have e2 : 2 * c2 / a1 * ((a2 + c / (2 * c2)) / (c / (2 * c2))) * H 0 =
        β / a1 * H 0 * (A2 / γ) := by
      rw [hβ, hA2, hγ]; ring
    linarith
  have hs0 : 0 ≤ s := (claim 0).1.trans (hT 0)
  have hb : ∀ n, a1 * Wm s ≤ q ^ n * H 0 := fun n =>
    (hlow s hs0).trans ((hmono _ _ (claim n).1 (hT n)).trans (claim n).2.1)
  have hlim : Filter.Tendsto (fun n : ℕ => q ^ n * H 0) Filter.atTop (nhds (0 * H 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  rw [zero_mul] at hlim
  have h1 : a1 * Wm s ≤ 0 := ge_of_tendsto' hlim hb
  have h2 := hWm0 s hs0
  nlinarith

end BQ4_FS

namespace BQ4_FS
open BramsonQueueing.FIFOKelly
variable {K J : ℕ}

lemma Wm_facts (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X) {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ j, X.W t j ≤ maximumWorkload X t) ∧ 0 ≤ maximumWorkload X t ∧
      ∃ j, X.W t j = maximumWorkload X t := by
  unfold maximumWorkload
  have hbdd : BddAbove (Set.range fun j => X.W t j) := (Set.finite_range _).bddAbove
  refine ⟨fun j => le_max_of_le_right (le_ciSup hbdd j), le_max_left _ _, ?_⟩
  haveI : Nonempty (Fin J) := ⟨⟨0, p.stations_pos⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => X.W t j)
  refine ⟨j, ?_⟩
  rw [← hj, max_eq_right (W_nonneg p X hX ht j)]

lemma emp_of (X : SixPaths K J) (j : Fin J) (t c2 : ℝ) (hc2 : 0 < c2)
    (h : emptyingTime X j t ≤ ENNReal.ofReal (c2 * maximumWorkload X t))
    (hpos : 0 < maximumWorkload X t) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 * c2 * maximumWorkload X t ∧ X.W (t + r) j = 0 := by
  have hlt : ENNReal.ofReal (c2 * maximumWorkload X t) <
      ENNReal.ofReal (2 * c2 * maximumWorkload X t) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  have h2 := lt_of_le_of_lt h hlt
  unfold emptyingTime at h2
  obtain ⟨r, hr⟩ := iInf_lt_iff.1 h2
  by_cases hw : X.W (t + r) j = 0
  · rw [iInf_pos hw] at hr
    refine ⟨r, r.2, ?_, hw⟩
    rw [← ENNReal.ofReal_coe_nnreal] at hr
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hr).le
  · rw [iInf_neg hw] at hr; exact absurd hr (not_lt_of_ge le_top)

theorem fifo_stable (p : Parameters K J) (hk : KellyType p) (hs : Subcritical p) :
    FluidStable (fifoModel p).Solution := by
  obtain ⟨c2, hc2, hET⟩ := emptying_time_bound p hs
  obtain ⟨G, hG0, hG⟩ := hh_bound p (kap0 p)
  have hmx := mmax_pos p
  have hmn := mmin_pos p
  have hcl := clow_pos p hs
  have hcp := cpw_pos p
  set κ := kap0 p with hκdef
  set Gt := (K : ℝ) * G * mmax p with hGt
  have hGt0 : 0 ≤ Gt := by positivity
  set a1 := clow p / mmax p with ha1
  set a2 := Gt * ((J : ℝ) / mmin p) + 1 with ha2
  set c := cpw p with hc
  set coef := (2 * c2 / a1) * ((a2 + c / (2 * c2)) / (c / (2 * c2))) with hcoef
  have hcoef0 : 0 ≤ coef := by positivity
  refine ⟨coef * Gt + 1, by positivity, ?_⟩
  intro X hsol t ht hNt
  have hX : BasicFluid p X := hsol.1
  have hF : FIFO p X := hsol.2
  have hSZ : ∀ s, 0 ≤ s → 0 ≤ ∑ k, X.Z s k := fun s hs0 =>
    Finset.sum_nonneg fun k _ => Z_nonneg p X hX hs0 k
  have hZleW : ∀ s, 0 ≤ s → ∑ k, X.Z s k ≤ (J : ℝ) / mmin p * maximumWorkload X s := by
    intro s hs0
    rw [sumZ_eq p X hX hk hs0]
    have hW := Wm_facts p X hX hs0
    calc ∑ j, X.W s j / Mst p j ≤ ∑ _j : Fin J, maximumWorkload X s / mmin p := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc X.W s j / Mst p j ≤ X.W s j / mmin p :=
                div_le_div_of_nonneg_left (W_nonneg p X hX hs0 j) hmn (mmin_le p _)
            _ ≤ _ := div_le_div_of_nonneg_right (hW.1 j) hmn.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hint_nonneg : ∀ a b, a ≤ b → 0 ≤ ∫ s in a..b, cpw p * ∑ j, (deriv (Wx X j) s) ^ 2 :=
    fun a b hab => intervalIntegral.integral_nonneg hab fun s _ =>
      mul_nonneg hcp.le (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hWm := endgame (Hf p X κ) (maximumWorkload X) (fun j s => X.W s j) a1 a2 c c2
    (by positivity) (by positivity) hcp hc2
    (fun s hs0 => (Wm_facts p X hX hs0).2.1)
    (fun s hs0 _ => (Wm_facts p X hX hs0).2.2)
    (fun s hs0 => by
      have hL := H_lower p X hX hF hk hs κ le_rfl hs0
      obtain ⟨j, hj⟩ := (Wm_facts p X hX hs0).2.2
      have h1 := W_le_sumZ p X hX hk hs0 j
      rw [hj] at h1
      have : clow p / mmax p * maximumWorkload X s ≤ clow p * ∑ k, X.Z s k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hmx]
        have := mul_le_mul_of_nonneg_left h1 hcl.le
        linarith
      linarith)
    (fun s hs0 => by
      have hU := H_upper p X hX hk κ hG0 hG hs0
      have h1 := hZleW s hs0
      have h2 := (Wm_facts p X hX hs0).2.1
      have : Gt * ∑ k, X.Z s k ≤ Gt * ((J : ℝ) / mmin p * maximumWorkload X s) :=
        mul_le_mul_of_nonneg_left h1 hGt0
      nlinarith)
    (fun s s' hs0 hss => by
      have := H_dec p X hX hF hk κ le_rfl hs0 hss
      have := hint_nonneg s s' hss
      linarith)
    (fun s s' j hs0 hss => by
      have hint := H_dec p X hX hF hk κ le_rfl hs0 hss.le
      have hs0' : 0 ≤ s' := hs0.trans hss.le
      have hftc : ∫ r in s..s', deriv (Wx X j) r = X.W s' j - X.W s j := by
        rw [ftc_lip (lipW p X hX j)]; simp only [Wx, max_eq_left hs0, max_eq_left hs0']
      have hcs := cs_ineq (measurable_deriv (Wx X j)) (dW_bound p X hX j) hss.le
      rw [hftc] at hcs
      have hmeasS : Measurable fun r => ∑ i, (deriv (Wx X i) r) ^ 2 :=
        Finset.measurable_sum _ fun i _ => (measurable_deriv _).pow_const 2
      have hbS : ∀ r, |∑ i, (deriv (Wx X i) r) ^ 2| ≤ ∑ _i : Fin J, (1 + LW p) ^ 2 := fun r =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (dW_bound p X hX i r) 2)
      have hb1 : ∀ r, |(deriv (Wx X j) r) ^ 2| ≤ (1 + LW p) ^ 2 := fun r => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (dW_bound p X hX j r) 2
      have hmon : ∫ r in s..s', (deriv (Wx X j) r) ^ 2 ≤ ∫ r in s..s', ∑ i, (deriv (Wx X i) r) ^ 2 :=
        intervalIntegral.integral_mono_on hss.le
          (ii_of_bound ((measurable_deriv _).pow_const 2) hb1 s s')
          (ii_of_bound hmeasS hbS s s')
          (fun r _ => Finset.single_le_sum (f := fun i => (deriv (Wx X i) r) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      rw [intervalIntegral.integral_const_mul] at hint
      have hd : 0 ≤ s' - s := by linarith
      have := mul_le_mul_of_nonneg_left hmon hd
      have := mul_le_mul_of_nonneg_left hcs hcp.le
      have := mul_le_mul_of_nonneg_left hint hd
      nlinarith)
    (fun s hs0 j hpos => emp_of X j s c2 hc2 (hET X hX s hs0 j) hpos)
  have hH0 : Hf p X κ 0 ≤ Gt * ∑ k, X.Z 0 k := H_upper p X hX hk κ hG0 hG le_rfl
  have hT : coef * Hf p X κ 0 ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left hH0 hcoef0
    have h2 := hSZ 0 le_rfl
    nlinarith
  have hWt := hWm t hT
  have hS0 : ∑ k, X.Z t k = 0 := by
    have := hZleW t ht
    rw [hWt, mul_zero] at this
    exact le_antisymm this (hSZ t ht)
  funext k
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Z_nonneg p X hX ht k).1 hS0 k
    (Finset.mem_univ k)

end BQ4_FS

open BramsonQueueing.FIFOKelly

theorem solution {K J : ℕ} (p : Parameters K J)
    (hk : KellyType p) (hs : Subcritical p) :
    FluidStable (fifoModel p).Solution := BQ4_FS.fifo_stable p hk hs
