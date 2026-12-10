-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_h
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:45.240774+00:00
-- url     : https://prove2.me/submissions/e03445e4-647a-49dd-8ff9-be759af8de60

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Mathlib
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_h`

Title: Sign of u coefficients in residue 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.34).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

private def r4Low {R : Type*} [CommSemiring R] (d : ℕ)
    (f g : PowerSeries R) : Prop :=
  ∀ j ≤ d, f.coeff j = g.coeff j

private theorem r4Low_mul {R : Type*} [CommSemiring R] {d : ℕ}
    {f g u v : PowerSeries R} (h : r4Low d f g) (h' : r4Low d u v) :
    r4Low d (f*u) (g*v) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

private theorem r4Low_prod {R : Type*} [CommSemiring R] (d : ℕ)
    (s : Finset ℕ) (f g : ℕ → PowerSeries R)
    (h : ∀ i ∈ s, r4Low d (f i) (g i)) :
    r4Low d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r4Low]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact r4Low_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private def r4Stable {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ i, r4Low i (f i) 1

private def r4Prod {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun d => (∏ i ∈ Finset.range d, f i).coeff d)

private theorem r4Prod_coeff {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4Stable f) (d N : ℕ) (hN : d ≤ N) :
    (r4Prod f).coeff d = (∏ i ∈ Finset.range N, f i).coeff d := by
  simp only [r4Prod, PowerSeries.coeff_mk]
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, ih]
    let p : PowerSeries R := ∏ i ∈ Finset.range N, f i
    have hh : r4Low N (p * f N) (p * 1) :=
      r4Low_mul (fun _ _ => rfl) (hf N)
    simpa only [mul_one, p] using (hh d hN).symm

private theorem r4Prod_low {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4Stable f) (N : ℕ) :
    r4Low N (r4Prod f) (∏ i ∈ Finset.range N, f i) :=
  fun d hd => r4Prod_coeff f hf d N hd

private theorem r4Prod_mul {R : Type*} [CommSemiring R]
    (f g : ℕ → PowerSeries R) (hf : r4Stable f) (hg : r4Stable g) :
    r4Prod (fun i => f i * g i) = r4Prod f * r4Prod g := by
  ext d
  simp only [r4Prod, PowerSeries.coeff_mk, Finset.prod_mul_distrib]
  exact (r4Low_mul (r4Prod_low f hf d) (r4Prod_low g hg d) d le_rfl).symm

private theorem r4Prod_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : ℕ → PowerSeries R) :
    PowerSeries.map f (r4Prod u) = r4Prod (fun i => PowerSeries.map f (u i)) := by
  ext d
  rw [PowerSeries.coeff_map]
  simp only [r4Prod, PowerSeries.coeff_mk]
  rw [← map_prod, PowerSeries.coeff_map]

private def r4Neg (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then 1 - X^(i+1) else 1

private def r4Geom (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)
    else 1

private theorem r4Neg_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4Stable (r4Neg R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · simp [r4Neg, h, PowerSeries.coeff_X_pow, show j ≠ i+1 by omega]
  · simp [r4Neg, h]

private theorem r4Geom_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4Stable (r4Geom R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · rw [r4Geom, if_pos h, PowerSeries.coeff_expand]
    by_cases hz : j = 0
    · simp [hz]
    · have hn : ¬ (i+1) ∣ j := by
        intro hh
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hh
        omega
      simp [hn, PowerSeries.coeff_one, hz]
  · simp [r4Geom, h]

private def r4P (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4Prod (r4Neg R s)

private def r4G (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4Prod (r4Geom R s)

private theorem r4PG (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4P R s * r4G R s = 1 := by
  classical
  rw [r4P, r4G, ← r4Prod_mul _ _ (r4Neg_stable R s) (r4Geom_stable R s)]
  have h : (fun i => r4Neg R s i * r4Geom R s i) = fun _ => (1 : PowerSeries R) := by
    funext i
    by_cases hi : s (i+1)
    · have hh := congrArg (PowerSeries.expand (i+1) (Nat.succ_ne_zero i))
          (PowerSeries.mk_one_mul_one_sub_eq_one R)
      rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at hh
      simpa [r4Neg, r4Geom, hi, mul_comm] using hh
    · simp [r4Neg, r4Geom, hi]
  rw [h]
  ext d
  simp [r4Prod]

private theorem r4P_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4P R s) = r4P S s := by
  classical
  rw [r4P, r4P, r4Prod_map]
  congr 1
  funext i
  by_cases h : s (i+1) <;> simp [r4Neg, h]

private theorem r4G_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4G R s) = r4G S s := by
  classical
  rw [r4G, r4G, r4Prod_map]
  congr 1
  funext i
  ext d
  by_cases h : s (i+1)
  · rw [PowerSeries.coeff_map]
    simp only [r4Geom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> simp
  · simp [r4Geom, h]

private theorem r4P_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4P R (fun k => s k ∨ t k) = r4P R s * r4P R t := by
  classical
  rw [r4P, r4P, r4P, ← r4Prod_mul _ _ (r4Neg_stable R s) (r4Neg_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4Neg, hs, ht]

private theorem r4P_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4P R s = r4P R t := by
  classical
  unfold r4P
  congr 1
  funext i
  simp [r4Neg, h _ (by omega : 0 < i+1)]

private theorem r4P_G_complement (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4P R s * r4G R (fun _ => True) = r4G R (fun k => ¬ s k) := by
  have h := r4P_union R s (fun k => ¬ s k) (fun k _ hk => hk.2 hk.1)
  have hall : r4P R (fun k => s k ∨ ¬ s k) = r4P R (fun _ => True) := by
    apply r4P_congr
    intro k hk
    exact ⟨fun _ => trivial, fun _ => Classical.em (s k)⟩
  rw [hall] at h
  calc
    _ = (r4P R s * r4G R (fun _ => True)) *
        (r4P R (fun k => ¬ s k) * r4G R (fun k => ¬ s k)) := by rw [r4PG, mul_one]
    _ = (r4P R s * r4P R (fun k => ¬ s k)) *
        r4G R (fun _ => True) * r4G R (fun k => ¬ s k) := by ring
    _ = _ := by rw [← h, r4PG, one_mul]

private theorem r4Geom_nonneg (s : ℕ → Prop) (i d : ℕ) :
    0 ≤ (r4Geom ℤ s i).coeff d := by
  classical
  by_cases h : s (i+1)
  · simp only [r4Geom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> norm_num
  · simp only [r4Geom, if_neg h, PowerSeries.coeff_one]
    split_ifs <;> norm_num

private theorem r4Geom_zero (s : ℕ → Prop) (i : ℕ) :
    (r4Geom ℤ s i).coeff 0 = 1 := by
  classical
  by_cases h : s (i+1) <;> simp [r4Geom, h, PowerSeries.coeff_expand]

private theorem r4Geom_partial_nonneg (s : ℕ → Prop) (N d : ℕ) :
    0 ≤ (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d := by
  induction N generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (ih x.1) (r4Geom_nonneg s N x.2))

private theorem r4G_nonneg (s : ℕ → Prop) (d : ℕ) : 0 ≤ (r4G ℤ s).coeff d :=
  by simpa [r4G, r4Prod] using r4Geom_partial_nonneg s d d

private theorem r4Geom_partial_mono (s : ℕ → Prop) (N d : ℕ) :
    (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d ≤
      (∏ i ∈ Finset.range (N+1), r4Geom ℤ s i).coeff d := by
  rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
  have hh := Finset.single_le_sum
    (s := Finset.HasAntidiagonal.antidiagonal d)
    (f := fun x : ℕ × ℕ => (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff x.1 *
      (r4Geom ℤ s N).coeff x.2)
    (fun x _ => mul_nonneg (r4Geom_partial_nonneg s N x.1) (r4Geom_nonneg s N x.2))
    (show (d,0) ∈ Finset.HasAntidiagonal.antidiagonal d from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))
  simpa only [Prod.fst, Prod.snd, r4Geom_zero, mul_one] using hh

private theorem r4G_pos (s : ℕ → Prop) (hs : s 1) (d : ℕ) : 1 ≤ (r4G ℤ s).coeff d := by
  classical
  have h : ∀ N, 1 ≤ N → 1 ≤ (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [r4Geom, hs, PowerSeries.coeff_expand]
    | succ N hN ih => exact ih.trans (r4Geom_partial_mono s N d)
  rw [r4G, r4Prod_coeff _ (r4Geom_stable ℤ s) d (d+1) (by omega)]
  exact h (d+1) (by omega)

/- Analytic realization of the stabilized denominator products. -/
private def r4Afac (s : ℕ → Prop) (q : ℂ) (i : ℕ) : ℂ := by
  classical
  exact if s (i+1) then 1-q^(i+1) else 1

private def r4A (s : ℕ → Prop) (q : ℂ) : ℂ := ∏' i : ℕ, r4Afac s q i

private theorem r4A_multipliable (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (r4Afac s q) := by
  classical
  let u : ℕ → ℂ := fun i => if s (i+1) then -(q^(i+1)) else 0
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
  have hsum : Summable (fun i => ‖u i‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom
    intro i
    by_cases hi : s (i+1)
    · simp [u, hi, norm_pow, pow_succ, mul_comm]
    · simp only [u, if_neg hi, norm_zero]
      positivity
  have hprod := multipliable_one_add_of_summable hsum
  apply hprod.congr
  intro i
  by_cases hi : s (i+1) <;> simp [r4Afac, u, hi, sub_eq_add_neg]

private theorem r4A_union (s t : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4A (fun k => s k ∨ t k) q = r4A s q * r4A t q := by
  classical
  unfold r4A
  rw [← (r4A_multipliable s q hq).tprod_mul (r4A_multipliable t q hq)]
  apply tprod_congr
  intro i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4Afac, hs, ht]

private def r4Eval (p : PowerSeries ℂ) (q z : ℂ) : Prop :=
  HasSum (fun d : ℕ => p.coeff d * q^d) z

private theorem r4Eval_mul {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4Eval p q z) (hr : r4Eval r q w) : r4Eval (p*r) q (z*w) := by
  unfold r4Eval at hp hr ⊢
  have h := hasSum_sum_range_mul_of_summable_norm hp.summable.norm hr.summable.norm
  rw [hp.tsum_eq, hr.tsum_eq] at h
  refine h.congr_fun ?_
  intro d
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ d := by have := Finset.mem_range.mp hi; omega
  rw [show q^d = q^i*q^(d-i) by rw [← pow_add, Nat.add_sub_of_le hle]]
  ring

private theorem r4Eval_sub {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4Eval p q z) (hr : r4Eval r q w) : r4Eval (p-r) q (z-w) := by
  unfold r4Eval at hp hr ⊢
  refine (hp.sub hr).congr_fun ?_
  intro i
  simp [sub_mul]

private theorem r4Eval_expand (p : PowerSeries ℂ) (q z : ℂ) (h : r4Eval p (q^5) z) :
    r4Eval (PowerSeries.expand 5 (by norm_num) p) q z := by
  let e : ℕ → ℕ := fun i => 5*i
  have he : Function.Injective e := by intro i j hij; dsimp [e] at hij; omega
  let f : ℕ → ℂ := fun i => (PowerSeries.expand 5 (by norm_num) p).coeff i * q^i
  have hzero : ∀ i ∉ Set.range e, f i = 0 := by
    intro i hi
    have hn : ¬ 5 ∣ i := by
      rintro ⟨j,hj⟩
      exact hi ⟨j,hj.symm⟩
    simp [f, PowerSeries.coeff_expand, hn]
  change HasSum f z
  apply (he.hasSum_iff hzero).mp
  refine h.congr_fun ?_
  intro i
  simp [f, e, PowerSeries.coeff_expand_mul, pow_mul]

private theorem r4Eval_unique (p r : PowerSeries ℂ) (f : ℂ → ℂ)
    (hp : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval p q (f q))
    (hr : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval r q (f q)) : p = r := by
  have aux (u : PowerSeries ℂ) (hu : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval u q (f q)) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun d => u.coeff d))
        0 ((1/16 : NNReal) : ENNReal) := by
    refine ⟨?_, by norm_num, ?_⟩
    · apply ENNReal.le_of_forall_nnreal_lt
      intro s hs
      rw [ENNReal.coe_lt_coe] at hs
      have hq : ‖((s : ℝ) : ℂ)‖ < (1/16 : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
        exact_mod_cast hs
      apply FormalMultilinearSeries.le_radius_of_summable_norm
      have hh := (hu ((s : ℝ) : ℂ) hq).summable.norm
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg] using hh
    · intro y hy
      rw [zero_add]
      have hy' : ‖y‖ < (1/16 : ℝ) := by
        have hy'' : ‖y‖ < ((1/16 : NNReal) : ℝ) := by
          simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
        simpa using hy''
      simpa only [r4Eval, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        using hu y hy'
  have hh := (aux p hp).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (aux r hr).hasFPowerSeriesAt
  ext d
  have h := congrArg (fun v : FormalMultilinearSeries ℂ ℂ ℂ => v.coeff d) hh
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h

open RNotesQseries.Pending.JTPFormalPSPentagonal

private theorem r4P_partial_bound (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d‖ ≤ (8 : ℝ)^N := by
  classical
  induction N generalizing d with
  | zero => by_cases hd : d=0 <;> simp [hd]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := norm_coeff_mul_apFactorPS_complex_le
          (∏ i ∈ Finset.range N, r4Neg ℂ s i) ((8 : ℝ)^N)
          (by positivity) ih d (N+1) 0 0
      calc
        _ ≤ 2 * (8 : ℝ)^N := by simpa [r4Neg, h, apFactorPS] using hh
        _ ≤ (8 : ℝ)^(N+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) N]
    · simp only [r4Neg, if_neg h, mul_one]
      exact (ih d).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by omega))

private theorem r4P_partial_bound_uniform (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d‖ ≤ (8 : ℝ)^(d+1) := by
  by_cases h : N ≤ d+1
  · exact (r4P_partial_bound s N d).trans (pow_le_pow_right₀ (by norm_num) h)
  · have hh := r4Prod_coeff (r4Neg ℂ s) (r4Neg_stable ℂ s) d N (by omega)
    have hh' := r4Prod_coeff (r4Neg ℂ s) (r4Neg_stable ℂ s) d (d+1) (by omega)
    rw [← hh, hh']
    exact r4P_partial_bound s (d+1) d

private theorem r4P_partial_eval (s : ℕ → Prop) (q : ℂ) (N : ℕ) :
    r4Eval (∏ i ∈ Finset.range N, r4Neg ℂ s i) q (∏ i ∈ Finset.range N, r4Afac s q i) := by
  classical
  induction N with
  | zero =>
    simpa [r4Eval] using (hasSum_single (0 : ℕ)
      (f := fun d => ((1 : PowerSeries ℂ).coeff d)*q^d)
      (by intro d hd; simp [PowerSeries.coeff_one, hd]))
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := hasSum_coeff_mul_apFactorPS_complex
          (∏ i ∈ Finset.range N, r4Neg ℂ s i) q
          (∏ i ∈ Finset.range N, r4Afac s q i) (N+1) 0 0 ih
      simpa [r4Eval, r4Neg, r4Afac, h, apFactorPS] using hh
    · simpa [r4Neg, r4Afac, h] using ih

private theorem r4P_eval (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < (1/16 : ℝ)) :
    r4Eval (r4P ℂ s) q (r4A s q) := by
  let f : ℕ → ℕ → ℂ := fun N d => (∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d*q^d
  let g : ℕ → ℂ := fun d => (r4P ℂ s).coeff d*q^d
  let bound : ℕ → ℝ := fun d => (8 : ℝ)^(d+1)*‖q‖^d
  have hb : Summable bound := summable_pentagonalProduct_bound_of_norm_lt_one_sixteenth hq
  have hab : ∀ d, Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    intro d
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨d, ?_⟩
    intro N hN
    dsimp [f,g,r4P]
    rw [r4Prod_coeff _ (r4Neg_stable ℂ s) d N hN]
  have hbound : ∀ᶠ N in atTop, ∀ d, ‖f N d‖ ≤ bound d :=
    Filter.Eventually.of_forall fun N d => by
      dsimp [f,bound]
      rw [norm_mul,norm_pow]
      gcongr
      exact r4P_partial_bound_uniform s N d
  have ht := tendsto_tsum_of_dominated_convergence hb hab hbound
  have hfinite : ∀ N, (∑' d, f N d) = ∏ i ∈ Finset.range N, r4Afac s q i :=
    fun N => (r4P_partial_eval s q N).tsum_eq
  have ha : Tendsto (fun N => ∑' d, f N d) atTop (𝓝 (r4A s q)) :=
    Filter.Tendsto.congr (fun N => (hfinite N).symm)
      (r4A_multipliable s q (by linarith : ‖q‖ < 1)).tendsto_prod_tprod_nat
  have heq := tendsto_nhds_unique ht ha
  have hg : Summable g := by
    apply hb.of_norm_bounded
    intro d
    dsimp [g,bound,r4P]
    rw [r4Prod_coeff _ (r4Neg_stable ℂ s) d d le_rfl, norm_mul, norm_pow]
    gcongr
    exact r4P_partial_bound_uniform s d d
  change HasSum g (r4A s q)
  rw [← heq]
  exact hg.hasSum

private def r4AP (a m k : ℕ) : Prop := ∃ i : ℕ, k = a+m*i
private def r4Triple (a b m k : ℕ) : Prop := r4AP a m k ∨ r4AP b m k ∨ r4AP m m k

private theorem r4A_ap (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (q : ℂ) :
    r4A (r4AP a m) q = RNotes.qPochhammerInfinity (q^a) (q^m) := by
  classical
  let e : ℕ → ℕ := fun i => a-1+m*i
  have he : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have hh : Function.mulSupport (r4Afac (r4AP a m) q) ⊆ Set.range e := by
    intro i hi
    have h : r4AP a m (i+1) := by
      by_contra h
      exact hi (by simp [r4Afac,h])
    rcases h with ⟨j,hj⟩
    exact ⟨j,by dsimp [e]; omega⟩
  rw [r4A, ← he.tprod_eq hh, RNotes.qPochhammerInfinity]
  apply tprod_congr
  intro i
  have hidx : e i+1 = a+m*i := by dsimp [e]; omega
  have hmem : r4AP a m (a+m*i) := ⟨i,rfl⟩
  simp only [r4Afac, hidx, if_pos hmem, RNotes.qPochhammerFactor, pow_add, pow_mul]

private theorem r4AP_mod (a m k : ℕ) (ha : 0 < a) (hm : a ≤ m) (hk : 0 < k) :
    r4AP a m k ↔ k % m = a % m := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨i,rfl⟩
    simp [Nat.add_mod]
  · intro h
    have hdiv := Nat.mod_add_div k m
    by_cases ham : a = m
    · subst a
      rw [Nat.mod_self] at h
      rw [h, zero_add] at hdiv
      have hq : 0 < k/m := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at hdiv
        exact (Nat.ne_of_gt hk) hdiv.symm
      refine ⟨k/m-1, ?_⟩
      calc
        k = m*(k/m) := hdiv.symm
        _ = m*((k/m-1)+1) := by
          have hcancel : k/m-1+1 = k/m :=
            Nat.sub_add_cancel (show 1 ≤ k/m from hq)
          rw [hcancel]
        _ = _ := by ring
    · have ha' : a < m := by omega
      rw [Nat.mod_eq_of_lt ha'] at h
      rw [h] at hdiv
      exact ⟨k/m, hdiv.symm⟩

private theorem r4Triple_disjoint (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a < m) (hb' : b < m) (hab : a ≠ b) :
    (∀ k, 0 < k → ¬ (r4AP a m k ∧ (r4AP b m k ∨ r4AP m m k))) ∧
    (∀ k, 0 < k → ¬ (r4AP b m k ∧ r4AP m m k)) := by
  constructor
  · intro k hk h
    rw [r4AP_mod a m k ha ha'.le hk, Nat.mod_eq_of_lt ha'] at h
    rcases h with ⟨h, hh | hh⟩
    · rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb'] at hh
      omega
    · rw [r4AP_mod m m k (by omega) le_rfl hk, Nat.mod_self] at hh
      omega
  · intro k hk h
    rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb',
      r4AP_mod m m k (by omega) le_rfl hk,Nat.mod_self] at h
    omega

private theorem r4A_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : a+b=m) (hab : a≠b) (q : ℂ) (hq : ‖q‖<1) :
    r4A (r4Triple a b m) q = RNotes.ramanujanTheta (-(q^a)) (-(q^b)) := by
  have h := r4Triple_disjoint a b m ha hb (by omega) (by omega) hab
  unfold r4Triple
  rw [r4A_union _ _ q hq h.1, r4A_union _ _ q hq h.2,
    r4A_ap a m ha (by omega), r4A_ap b m hb (by omega), r4A_ap m m (by omega) (by omega)]
  by_cases hz : q=0
  · subst q
    simp [show a≠0 by omega,show b≠0 by omega,show m≠0 by omega,
      RNotes.qPochhammerInfinity,RNotes.qPochhammerFactor,RNotes.ramanujanTheta_right_zero]
  · have hp : (-(q^a)) * (-(q^b)) = q^m := by rw [neg_mul_neg, ← pow_add, hs]
    have hnorm : ‖(-(q^a)) * (-(q^b))‖<1 := by
      rw [hp,norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [RNotes.ramanujanTheta_eq_thetaProduct _ _
      (neg_ne_zero.mpr (pow_ne_zero a hz)) (neg_ne_zero.mpr (pow_ne_zero b hz)) hnorm,
      RNotes.ramanujanThetaProduct,hp]
    simp only [neg_neg]
    ring

private theorem r4A_congr {s t : ℕ → Prop} (q : ℂ)
    (h : ∀ k, 0<k → (s k ↔ t k)) : r4A s q = r4A t q := by
  classical
  apply tprod_congr
  intro i
  simp [r4Afac, h (i+1) (by omega)]

private def r4D (k : ℕ) : Prop := k%5=2 ∨ k%5=3
private def r4N (k : ℕ) : Prop := k%5=1 ∨ k%5=4
private def r4Five (k : ℕ) : Prop := k%5=0
private def r4U (R : Type*) [CommRing R] : PowerSeries R := r4P R r4N * r4G R r4D

private theorem r4A_all (q : ℂ) : r4A (fun _ => True) q = RNotes.eulerFunction q := by
  unfold r4A RNotes.eulerFunction RNotes.qPochhammerInfinity
  apply tprod_congr
  intro i
  simp [r4Afac,RNotes.qPochhammerFactor,pow_succ,mul_comm]

private theorem r4A_five (q : ℂ) : r4A r4Five q = RNotes.eulerFunction (q^5) := by
  calc
    _ = r4A (r4AP 5 5) q := by
      apply r4A_congr
      intro k hk
      rw [r4AP_mod 5 5 k (by decide) (by decide) hk]
      simp [r4Five]
    _ = _ := r4A_ap 5 5 (by decide) (by decide) q

private theorem r4P_five_expand :
    r4P ℂ r4Five = PowerSeries.expand 5 (by norm_num) (r4P ℂ (fun _ => True)) := by
  apply r4Eval_unique _ _ (fun q => RNotes.eulerFunction (q^5))
  · intro q hq
    simpa only [r4A_five] using r4P_eval r4Five q hq
  · intro q hq
    have hq' : ‖q^5‖ < (1/16 : ℝ) := by
      rw [norm_pow]
      have hp : ‖q‖^4 ≤ 1 := by
        simpa using (pow_le_pow_of_le_one (norm_nonneg q) (show ‖q‖ ≤ 1 by linarith) (show 0 ≤ (4 : ℕ) by omega))
      rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one]
      have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg q)
      linarith
    apply r4Eval_expand
    simpa only [r4A_all] using r4P_eval (fun _ => True) (q^5) hq'

/- Bilateral theta coefficients and the two exact five-sections. -/
private def r4E (a b c : ℕ) (k : ℤ) : ℕ :=
  c + a*RNotes.thetaForwardExponent k + b*RNotes.thetaBackwardExponent k

private theorem r4E2 (a b c : ℕ) (k : ℤ) :
    2*(r4E a b c k : ℤ) = ((a:ℤ)+b)*k*k+((a:ℤ)-b)*k+2*c := by
  simp only [r4E,Nat.cast_add,Nat.cast_mul,RNotes.thetaForwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  calc
    _ = 2*(c:ℤ) + (a:ℤ)*(2*RNotes.thetaForwardInteger k) +
        (b:ℤ)*(2*RNotes.thetaBackwardInteger k) := by ring
    _ = _ := by rw [RNotes.two_mul_thetaForwardInteger,RNotes.two_mul_thetaBackwardInteger]; ring

private theorem r4sign (k : ℤ) :
    (-1:ℂ)^(RNotes.thetaForwardExponent k+RNotes.thetaBackwardExponent k) = (-1:ℂ)^k := by
  rw [← zpow_natCast,Nat.cast_add,RNotes.thetaForwardExponent_cast,RNotes.thetaBackwardExponent_cast]
  have h : RNotes.thetaForwardInteger k+RNotes.thetaBackwardInteger k =
      k+2*RNotes.thetaBackwardInteger k := by
    have := RNotes.thetaForwardInteger_sub_backwardInteger k
    omega
  rw [h,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
  norm_num

private def r4T (a b c : ℕ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun d => ∑' k : ℤ, if r4E a b c k=d then (-1:ℂ)^k else 0)

private theorem r4T_eval (a b c : ℕ) (ha : 0<a) (hb : 0<b)
    (q : ℂ) (hq : ‖q‖<1) :
    r4Eval (r4T a b c) q (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
  classical
  have hn : ‖(-(q^a)) * (-(q^b))‖<1 := by
    rw [neg_mul_neg, ← pow_add,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs := RNotes.thetaSummable_of_norm_mul_lt_one _ _ hn
  unfold RNotes.ThetaSummable at hs
  have hh := hs.hasSum.mul_left (q^c)
  have ht : HasSum (fun k : ℤ => (-1:ℂ)^k*q^(r4E a b c k))
      (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
    refine hh.congr_fun ?_
    intro k
    unfold RNotes.ramanujanThetaTerm r4E
    rw [show -(q^a) = (-1:ℂ)*q^a by ring,
      show -(q^b) = (-1:ℂ)*q^b by ring]
    simp only [mul_pow, ← pow_mul, pow_add]
    have hsign := r4sign k
    rw [pow_add] at hsign
    rw [← hsign]
    ring
  unfold r4Eval
  refine (ht.tsum_fiberwise (r4E a b c)).congr_fun ?_
  intro d
  rw [tsum_subtype (r4E a b c ⁻¹' {d})
    (fun k : ℤ => (-1:ℂ)^k * q^(r4E a b c k))]
  simp only [r4T,PowerSeries.coeff_mk,← tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases hk : r4E a b c k=d
  · simp [Set.indicator,Set.mem_preimage,hk]
  · simp [Set.indicator,Set.mem_preimage,hk]

private theorem r4T_shift (a b c : ℕ) :
    r4T a b c = X^c * r4T a b 0 := by
  classical
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hd : c≤d
  · rw [if_pos hd]
    simp only [r4T,PowerSeries.coeff_mk]
    apply tsum_congr
    intro k
    have hh : r4E a b c k=d ↔ r4E a b 0 k=d-c := by unfold r4E; omega
    simp only [hh]
  · rw [if_neg hd]
    simp only [r4T,PowerSeries.coeff_mk]
    have hz : (fun k : ℤ => if r4E a b c k = d then (-1:ℂ)^k else 0) =
        fun _ => (0:ℂ) := by
      funext k
      have hh : r4E a b c k ≠ d := by unfold r4E; omega
      simp [hh]
    rw [hz, tsum_zero]

private theorem r4T_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hm : a+b=m) (hab : a≠b) : r4T a b 0 = r4P ℂ (r4Triple a b m) := by
  apply r4Eval_unique _ _ (fun q => RNotes.ramanujanTheta (-(q^a)) (-(q^b)))
  · intro q hq
    simpa using r4T_eval a b 0 ha hb q (by linarith : ‖q‖<1)
  · intro q hq
    simpa only [r4A_triple a b m ha hb hm hab q (by linarith : ‖q‖<1)] using
      r4P_eval (r4Triple a b m) q hq

private theorem r4A_N (q : ℂ) (hq : ‖q‖<1) :
    r4A r4N q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-q) (-(q^4)) := by
  rw [← r4A_five, ← r4A_union r4N r4Five q hq (by intro k hk; simp [r4N,r4Five]; omega)]
  have h : r4A (fun k => r4N k ∨ r4Five k) q = r4A (r4Triple 1 4 5) q := by
    apply r4A_congr
    intro k hk
    unfold r4Triple r4N r4Five
    rw [r4AP_mod 1 5 k (by decide) (by decide) hk,
      r4AP_mod 4 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4A_triple 1 4 5 (by decide) (by decide) (by decide) (by decide) q hq,pow_one]

private theorem r4A_D (q : ℂ) (hq : ‖q‖<1) :
    r4A r4D q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
  rw [← r4A_five, ← r4A_union r4D r4Five q hq (by intro k hk; simp [r4D,r4Five]; omega)]
  have h : r4A (fun k => r4D k ∨ r4Five k) q = r4A (r4Triple 2 3 5) q := by
    apply r4A_congr
    intro k hk
    unfold r4Triple r4D r4Five
    rw [r4AP_mod 2 5 k (by decide) (by decide) hk,
      r4AP_mod 3 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4A_triple 2 3 5 (by decide) (by decide) (by decide) (by decide) q hq]

private theorem r4Quintuple :
    (r4T 4 11 0 - r4T 1 14 1)*r4P ℂ r4D =
      r4P ℂ r4N * r4P ℂ r4Five := by
  apply r4Eval_unique _ _ (fun q => r4A r4N q * RNotes.eulerFunction (q^5))
  · intro q hq
    have hq' : ‖q‖<1 := by linarith
    have h := r4Eval_mul (r4Eval_sub (r4T_eval 4 11 0 (by decide) (by decide) q hq')
      (r4T_eval 1 14 1 (by decide) (by decide) q hq')) (r4P_eval r4D q hq)
    have he : (RNotes.ramanujanTheta (-(q^4)) (-(q^11)) -
        q*RNotes.ramanujanTheta (-q) (-(q^14))) *
          RNotes.ramanujanTheta (-(q^2)) (-(q^3)) =
        RNotes.ramanujanTheta (-q) (-(q^4)) * RNotes.eulerFunction (q^5) := by
      by_cases hz : q=0
      · subst q
        simp [RNotes.ramanujanTheta_right_zero,RNotes.eulerFunction,
          RNotes.qPochhammerInfinity,RNotes.qPochhammerFactor]
      · have hqcore := RNotes.PartI.Chapter01.Entry_1_3_1_Products.NQ_core q hq' hz
        simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.NQ,one_pow,one_mul] using hqcore
    rw [← r4A_D q hq', ← r4A_N q hq'] at he
    have hq5 := RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one q hq' 5 (by decide)
    have hne : RNotes.eulerFunction (q^5) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq5 hq5
    have hh : (RNotes.ramanujanTheta (-(q^4)) (-(q^11)) -
        q*RNotes.ramanujanTheta (-q) (-(q^14))) * r4A r4D q =
        r4A r4N q * RNotes.eulerFunction (q^5) := by
      apply mul_right_cancel₀ hne
      linear_combination he
    simpa only [pow_zero,pow_one,one_mul,hh] using h
  · intro q hq
    simpa only [r4A_five] using r4Eval_mul (r4P_eval r4N q hq) (r4P_eval r4Five q hq)

private theorem r4U_times_five :
    r4U ℂ * r4P ℂ r4Five = r4T 4 11 0 - r4T 1 14 1 := by
  have h := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ r4D) r4Quintuple
  change (_ * r4P ℂ r4D)*r4G ℂ r4D = (_ * _)*r4G ℂ r4D at h
  rw [mul_assoc,r4PG,mul_one] at h
  rw [h,r4U]
  ring

/- Exact connection to the platform polynomial: no convergence assumptions. -/
private theorem r4Geom_poly_low (N i : ℕ) :
    r4Low N
      ((↑(∑ j ∈ Finset.range (N+1), (Polynomial.X : Polynomial ℤ)^((i+1)*j)) : PowerSeries ℤ))
      (PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)) := by
  intro d hd
  rw [Polynomial.coeff_coe,Polynomial.finsetSum_coeff,PowerSeries.coeff_expand,PowerSeries.coeff_mk]
  simp only [Pi.one_apply,Polynomial.coeff_X_pow]
  by_cases h : (i+1)∣d
  · obtain ⟨j,hj⟩ := h
    have hjle : j≤N := by
      have hh : j≤(i+1)*j := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right j (show 1 ≤ i + 1 from by omega)
      exact hh.trans (by rw [← hj]; exact hd)
    rw [if_pos ⟨j,hj⟩,Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      have hn : (i+1)*k ≠ d := by
        intro he
        apply hkj
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (he.trans hj)
      simp [hn,Ne.symm hn]
    · intro hnj
      exact False.elim (hnj (Finset.mem_range.mpr (by omega)))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : (i+1)*j≠d := fun he => h ⟨j,he.symm⟩
    simp [hn,Ne.symm hn]

private def r4PlatformFac (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else if k%5=1 ∨ k%5=4 then 1-Polynomial.X^k
    else ∑ j ∈ Finset.range (N+1), Polynomial.X^(k*j)

private theorem r4Platform_low (N i : ℕ) :
    r4Low N (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ)
      (r4Neg ℤ r4N i * r4Geom ℤ r4D i) := by
  classical
  have h : (i+1)%5<5 := Nat.mod_lt _ (by decide)
  interval_cases hres : (i+1)%5 <;>
    first
    | simpa [r4PlatformFac,r4Neg,r4Geom,r4N,r4D,hres] using r4Geom_poly_low N i
    | simp [r4PlatformFac,r4Neg,r4Geom,r4N,r4D,hres,r4Low,Polynomial.coeff_coe,
        Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_pow,
        PowerSeries.coeff_one,PowerSeries.coeff_X_pow]

private theorem r4U_coeff (N : ℕ) : ch04U N = (r4U ℤ).coeff N := by
  classical
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩; omega
  have hpoly : ch04ProductTrunc true N = ∏ i ∈ Finset.range N, r4PlatformFac N (i+1) := by
    unfold ch04ProductTrunc
    rw [hset,Finset.prod_image (by
      intro a ha b hb h
      change a + 1 = b + 1 at h
      omega)] <;> rfl
  rw [ch04U,hpoly,r4U,r4P,r4G,← r4Prod_mul _ _ (r4Neg_stable ℤ r4N) (r4Geom_stable ℤ r4D)]
  simp only [r4Prod,PowerSeries.coeff_mk]
  have hh := r4Low_prod N (Finset.range N)
    (fun i => (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ))
    (fun i => r4Neg ℤ r4N i*r4Geom ℤ r4D i)
    (fun i _ => r4Platform_low N i) N le_rfl
  change PowerSeries.coeff N
    (∏ i ∈ Finset.range N, (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (r4PlatformFac N (i+1))) = _ at hh
  rw [← map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ)),Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe] at hh
  exact hh



/- Extract the residue-three section directly, with both bilateral signs. -/
private def r4Section3 (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+3))

private theorem r4Section3_sub (p q : PowerSeries ℂ) :
    r4Section3 (p-q) = r4Section3 p - r4Section3 q := by
  ext d
  simp [r4Section3]

private theorem r4Section3_mul_expand (p q : PowerSeries ℂ) :
    r4Section3 (p * PowerSeries.expand 5 (by decide) q) = r4Section3 p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by decide) p q d 3 (by decide)
  rw [r4Section3, PowerSeries.coeff_mk, h, mul_comm (r4Section3 p) q,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4Section3, PowerSeries.coeff_mk, mul_comm]

private theorem r4Section3_theta (a b c A B C : ℕ) (r : ℤ) (s : ℂ)
    (he : ∀ k : ℤ, r4E a b c (5*k+r) = 5*r4E A B C k + 3)
    (hr : ∀ k : ℤ, ∀ n : ℕ, r4E a b c k = 5*n+3 → ∃ l : ℤ, k=5*l+r)
    (hs : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = s*(-1:ℂ)^k) :
    r4Section3 (r4T a b c) = PowerSeries.C s * r4T A B C := by
  classical
  ext n
  rw [PowerSeries.coeff_C_mul]
  simp only [r4Section3, r4T, PowerSeries.coeff_mk]
  let f : ℤ → ℂ := fun k => if r4E a b c k=5*n+3 then (-1:ℂ)^k else 0
  let e : ℤ → ℤ := fun k => 5*k+r
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have h : r4E a b c k=5*n+3 := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨l,hl⟩ := hr k n h
    exact ⟨l,hl.symm⟩
  change (∑' k, f k) = _
  rw [← hinj.tsum_eq hsup, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f,e]
  rw [he,hs]
  by_cases h : r4E A B C k=n
  · simp [h]
  · have hh : 5*r4E A B C k+3 ≠ 5*n+3 := by omega
    simp [h,hh]

private theorem r4Section3_T1 : r4Section3 (r4T 4 11 0) = r4T 64 11 4 := by
  have h : r4Section3 (r4T 4 11 0) = PowerSeries.C (1:ℂ) * r4T 64 11 4 := by
    apply r4Section3_theta 4 11 0 64 11 4 2 1
    · intro k
      have h1 := r4E2 4 11 0 (5*k+2)
      have h2 := r4E2 64 11 4 k
      norm_num at h1 h2
      have hh : (r4E 4 11 0 (5*k+2):ℤ)=5*(r4E 64 11 4 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 4 11 0 k
      have h2 : (r4E 4 11 0 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      refine ⟨9*(k*k)-4*k-6*(n:ℤ)-4, ?_⟩
      linear_combination 3*h1 - 6*h2
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
  simpa using h

private theorem r4Section3_T2 : r4Section3 (r4T 1 14 1) = r4T 61 14 3 := by
  have h : r4Section3 (r4T 1 14 1) = PowerSeries.C (1:ℂ) * r4T 61 14 3 := by
    apply r4Section3_theta 1 14 1 61 14 3 2 1
    · intro k
      have h1 := r4E2 1 14 1 (5*k+2)
      have h2 := r4E2 61 14 3 k
      norm_num at h1 h2
      have hh : (r4E 1 14 1 (5*k+2):ℤ)=5*(r4E 61 14 3 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 1 14 1 k
      have h2 : (r4E 1 14 1 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      refine ⟨6*(k*k)-5*k-4*(n:ℤ)-2, ?_⟩
      linear_combination 2*h1 - 4*h2
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
  simpa using h

private def r4AllowedA (k : ℕ) : Prop := ¬ r4Triple 61 14 75 k
private def r4AllowedB (k : ℕ) : Prop := ¬ r4Triple 64 11 75 k

private theorem r4U_section3 :
    r4Section3 (r4U ℂ) =
      -(X^3 * (r4G ℂ r4AllowedA - X * r4G ℂ r4AllowedB)) := by
  have h := congrArg r4Section3 r4U_times_five
  change r4Section3 (r4U ℂ * r4P ℂ r4Five) = r4Section3 (_-_) at h
  rw [r4P_five_expand,r4Section3_mul_expand,r4Section3_sub,r4Section3_T1,r4Section3_T2,
    r4T_shift 64 11 4,r4T_shift 61 14 3,
    r4T_triple 64 11 75 (by decide) (by decide) (by decide) (by decide),
    r4T_triple 61 14 75 (by decide) (by decide) (by decide) (by decide)] at h
  let J := r4G ℂ (fun _ => True)
  have hh := congrArg (fun p : PowerSeries ℂ => p*J) h
  change (r4Section3 (r4U ℂ) * r4P ℂ (fun _ => True))*J =
    (X^4*r4P ℂ (r4Triple 64 11 75) - X^3*r4P ℂ (r4Triple 61 14 75))*J at hh
  have hJ : r4P ℂ (fun _ => True)*J = 1 := r4PG ℂ (fun _ => True)
  have hB : r4P ℂ (r4Triple 64 11 75)*J = r4G ℂ r4AllowedB :=
    r4P_G_complement ℂ _
  have hA : r4P ℂ (r4Triple 61 14 75)*J = r4G ℂ r4AllowedA :=
    r4P_G_complement ℂ _
  calc
    r4Section3 (r4U ℂ) = (r4Section3 (r4U ℂ)*r4P ℂ (fun _ => True))*J := by
      rw [mul_assoc,hJ,mul_one]
    _ = _ := hh
    _ = X^4*(r4P ℂ (r4Triple 64 11 75)*J) -
        X^3*(r4P ℂ (r4Triple 61 14 75)*J) := by ring
    _ = _ := by
      rw [hA,hB,show (X:PowerSeries ℂ)^4 = X^3 * X by rw [← pow_succ]]
      ring

/- Coefficientwise comparison.  No use of the admitted partition formula. -/
private def r4NN (p : PowerSeries ℤ) : Prop := ∀ d, 0 ≤ p.coeff d

private theorem r4NN_mul {p q : PowerSeries ℤ} (hp : r4NN p) (hq : r4NN q) :
    r4NN (p*q) := by
  intro d
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private theorem r4NN_add {p q : PowerSeries ℤ} (hp : r4NN p) (hq : r4NN q) :
    r4NN (p+q) := by
  intro d
  rw [map_add]
  exact add_nonneg (hp d) (hq d)

private theorem r4NN_X (a : ℕ) : r4NN ((X:PowerSeries ℤ)^a) := by
  intro d
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private theorem r4NN_partial (f : ℕ → PowerSeries ℤ) (hf : ∀ i, r4NN (f i)) (N : ℕ) :
    r4NN (∏ i ∈ Finset.range N, f i) := by
  induction N with
  | zero =>
    intro d
    simp only [Finset.range_zero,Finset.prod_empty,PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact r4NN_mul ih (hf N)

private theorem r4G_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0<k → (s k ↔ t k)) : r4G R s = r4G R t := by
  classical
  unfold r4G
  congr 1
  funext i
  simp [r4Geom, h (i+1) (by omega)]

private theorem r4G_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0<k → ¬ (s k ∧ t k)) :
    r4G R (fun k => s k ∨ t k) = r4G R s * r4G R t := by
  classical
  unfold r4G
  rw [← r4Prod_mul _ _ (r4Geom_stable R s) (r4Geom_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4Geom,hs,ht]

private def r4H (a : ℕ) : PowerSeries ℤ :=
  r4Geom ℤ (fun _ => True) (a-1)

private theorem r4H_nonneg (a : ℕ) : r4NN (r4H a) :=
  fun d => r4Geom_nonneg (fun _ => True) (a-1) d

private theorem r4H_low (i a : ℕ) (ha : i<a) : r4Low i (r4H a) 1 :=
  fun j hj => r4Geom_stable ℤ (fun _ => True) (a-1) j (by omega)

private theorem r4H_inv (a : ℕ) (ha : 0<a) :
    r4H a * (1-X^a) = 1 := by
  have h := congrArg (PowerSeries.expand (a-1+1) (by omega))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  rw [map_mul,map_one,map_sub,map_one,PowerSeries.expand_X] at h
  simpa [r4H,r4Geom,show a-1+1=a by omega] using h

private theorem r4G_single (a : ℕ) (ha : 0<a) :
    r4G ℤ (fun k => k=a) = r4H a := by
  classical
  ext d
  rw [r4G,r4Prod_coeff _ (r4Geom_stable ℤ (fun k => k=a)) d (max d a) (le_max_left _ _)]
  have hm : a-1 ∈ Finset.range (max d a) := Finset.mem_range.mpr (by omega)
  rw [Finset.prod_eq_single (a-1)]
  · simp [r4H,r4Geom,show a-1+1=a by omega]
  · intro i hi hn
    have hh : i+1≠a := by omega
    simp [r4Geom,hh]
  · exact fun hn => (hn hm).elim

private theorem r4G_remove_mul (s : ℕ → Prop) (a : ℕ) (ha : 0<a) (hs : s a) :
    r4G ℤ s * (1-X^a) = r4G ℤ (fun k => s k ∧ k≠a) := by
  have he : r4G ℤ s = r4G ℤ (fun k => (s k ∧ k≠a) ∨ k=a) := by
    apply r4G_congr
    intro k hk
    by_cases h : k=a
    · subst k
      simp [hs]
    · simp [h]
  rw [he,r4G_union ℤ _ _ (by intro k hk h; exact h.1.2 h.2),r4G_single a ha,
    mul_assoc,r4H_inv a ha,mul_one]

private theorem r4G_ap (a : ℕ) (ha : 0<a) (ha' : a≤75) :
    r4G ℤ (r4AP a 75) = r4Prod (fun i => r4H (a+75*i)) := by
  classical
  have hst : r4Stable (fun i => r4H (a+75*i)) := by
    intro i j hj
    exact r4H_low i (a+75*i) (by omega) j hj
  ext d
  let N := d+1
  rw [r4G,r4Prod_coeff _ (r4Geom_stable ℤ (r4AP a 75)) d (75*N) (by dsimp [N]; omega),
    r4Prod_coeff _ hst d N (by dsimp [N]; omega)]
  let e : ℕ → ℕ := fun i => a+75*i-1
  have hset : (Finset.range (75*N)).filter (fun i => r4AP a 75 (i+1)) =
      (Finset.range N).image e := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨hi,j,hj⟩
      exact ⟨j,by omega,by dsimp [e]; omega⟩
    · rintro ⟨j,hj,rfl⟩
      constructor
      · dsimp [e]; omega
      · exact ⟨j,by dsimp [e]; omega⟩
  have hprod :
      (∏ i ∈ Finset.range (75*N), r4Geom ℤ (r4AP a 75) i) =
        ∏ i ∈ (Finset.range (75*N)).filter (fun i => r4AP a 75 (i+1)),
          r4Geom ℤ (fun _ => True) i := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : r4AP a 75 (i+1) <;> simp [r4Geom,h]
  rw [hprod,hset,Finset.prod_image (by intro i hi j hj h; dsimp [e] at h; omega)]
  rfl

private def r4Common (k : ℕ) : Prop := r4AllowedA k ∧ r4AllowedB k

private theorem r4AllowedA_mod (k : ℕ) (hk : 0<k) :
    r4AllowedA k ↔ k%75≠0 ∧ k%75≠14 ∧ k%75≠61 := by
  unfold r4AllowedA r4Triple
  rw [r4AP_mod 14 75 k (by decide) (by decide) hk,
    r4AP_mod 61 75 k (by decide) (by decide) hk,
    r4AP_mod 75 75 k (by decide) (by decide) hk]
  norm_num <;> tauto

private theorem r4AllowedB_mod (k : ℕ) (hk : 0<k) :
    r4AllowedB k ↔ k%75≠0 ∧ k%75≠11 ∧ k%75≠64 := by
  unfold r4AllowedB r4Triple
  rw [r4AP_mod 11 75 k (by decide) (by decide) hk,
    r4AP_mod 64 75 k (by decide) (by decide) hk,
    r4AP_mod 75 75 k (by decide) (by decide) hk]
  norm_num <;> tauto

private theorem r4Common_mod (k : ℕ) (hk : 0<k) :
    r4Common k ↔ (k%75≠0 ∧ k%75≠14 ∧ k%75≠61) ∧
      (k%75≠0 ∧ k%75≠11 ∧ k%75≠64) := by
  unfold r4Common
  rw [r4AllowedA_mod k hk,r4AllowedB_mod k hk]

private def r4BlockA (i : ℕ) : PowerSeries ℤ :=
  r4H (11+75*i) * r4H (64+75*i)

private def r4BlockB (i : ℕ) : PowerSeries ℤ :=
  r4H (14+75*i) * r4H (61+75*i)

private theorem r4BlockA_stable : r4Stable r4BlockA := by
  intro i
  have h := r4Low_mul (r4H_low i (11+75*i) (by omega))
    (r4H_low i (64+75*i) (by omega))
  simpa [r4BlockA] using h

private theorem r4BlockB_stable : r4Stable r4BlockB := by
  intro i
  have h := r4Low_mul (r4H_low i (14+75*i) (by omega))
    (r4H_low i (61+75*i) (by omega))
  simpa [r4BlockB] using h

private theorem r4BlockA_nn (i : ℕ) : r4NN (r4BlockA i) :=
  r4NN_mul (r4H_nonneg _) (r4H_nonneg _)

private theorem r4BlockB_nn (i : ℕ) : r4NN (r4BlockB i) :=
  r4NN_mul (r4H_nonneg _) (r4H_nonneg _)

private theorem r4G_factorA :
    r4G ℤ r4AllowedA = r4G ℤ r4Common * r4Prod r4BlockA := by
  have h : r4G ℤ r4AllowedA =
      r4G ℤ (fun k => r4Common k ∨ (r4AP 11 75 k ∨ r4AP 64 75 k)) := by
    apply r4G_congr
    intro k hk
    rw [r4AllowedA_mod k hk,r4Common_mod k hk,
      r4AP_mod 11 75 k (by decide) (by decide) hk,
      r4AP_mod 64 75 k (by decide) (by decide) hk]
    norm_num <;> omega
  rw [h,r4G_union ℤ _ _ (by
    intro k hk
    rw [r4Common_mod k hk,r4AP_mod 11 75 k (by decide) (by decide) hk,
      r4AP_mod 64 75 k (by decide) (by decide) hk]
    norm_num <;> omega),
    r4G_union ℤ _ _ (by
      intro k hk
      rw [r4AP_mod 11 75 k (by decide) (by decide) hk,
        r4AP_mod 64 75 k (by decide) (by decide) hk]
      norm_num <;> omega),
    r4G_ap 11 (by decide) (by decide),r4G_ap 64 (by decide) (by decide)]
  rw [← r4Prod_mul _ _
    (fun i => r4H_low i (11+75*i) (by omega))
    (fun i => r4H_low i (64+75*i) (by omega))]
  rfl

private theorem r4G_factorB :
    r4G ℤ r4AllowedB = r4G ℤ r4Common * r4Prod r4BlockB := by
  have h : r4G ℤ r4AllowedB =
      r4G ℤ (fun k => r4Common k ∨ (r4AP 14 75 k ∨ r4AP 61 75 k)) := by
    apply r4G_congr
    intro k hk
    rw [r4AllowedB_mod k hk,r4Common_mod k hk,
      r4AP_mod 14 75 k (by decide) (by decide) hk,
      r4AP_mod 61 75 k (by decide) (by decide) hk]
    norm_num <;> omega
  rw [h,r4G_union ℤ _ _ (by
    intro k hk
    rw [r4Common_mod k hk,r4AP_mod 14 75 k (by decide) (by decide) hk,
      r4AP_mod 61 75 k (by decide) (by decide) hk]
    norm_num <;> omega),
    r4G_union ℤ _ _ (by
      intro k hk
      rw [r4AP_mod 14 75 k (by decide) (by decide) hk,
        r4AP_mod 61 75 k (by decide) (by decide) hk]
      norm_num <;> omega),
    r4G_ap 14 (by decide) (by decide),r4G_ap 61 (by decide) (by decide)]
  rw [← r4Prod_mul _ _
    (fun i => r4H_low i (14+75*i) (by omega))
    (fun i => r4H_low i (61+75*i) (by omega))]
  rfl

private def r4Delta : PowerSeries ℤ := (1-X^3)*(1-X^50)

private theorem r4Common_cancel :
    r4G ℤ r4Common * r4Delta = r4G ℤ (fun k => (r4Common k ∧ k≠3) ∧ k≠50) := by
  have h3 : r4Common 3 := by rw [r4Common_mod 3 (by decide)]; decide
  have h50 : r4Common 50 := by rw [r4Common_mod 50 (by decide)]; decide
  unfold r4Delta
  rw [← mul_assoc,r4G_remove_mul r4Common 3 (by decide) h3,
    r4G_remove_mul (fun k => r4Common k ∧ k≠3) 50 (by decide) ⟨h50,by decide⟩]

private theorem r4Block_difference (i : ℕ) :
    r4BlockA i - r4BlockB i =
      r4Delta * (X^(11+75*i) * r4BlockA i * r4BlockB i) := by
  let a := 11+75*i
  let b := 64+75*i
  let c := 14+75*i
  let d := 61+75*i
  let A := r4BlockA i
  let B := r4BlockB i
  have ha : A * ((1-X^a)*(1-X^b)) = 1 := by
    change (r4H a*r4H b)*((1-X^a)*(1-X^b))=1
    calc
      _ = (r4H a*(1-X^a))*(r4H b*(1-X^b)) := by ring
      _ = _ := by rw [r4H_inv a (by dsimp [a]; omega),r4H_inv b (by dsimp [b]; omega),mul_one]
  have hb : B * ((1-X^c)*(1-X^d)) = 1 := by
    change (r4H c*r4H d)*((1-X^c)*(1-X^d))=1
    calc
      _ = (r4H c*(1-X^c))*(r4H d*(1-X^d)) := by ring
      _ = _ := by rw [r4H_inv c (by dsimp [c]; omega),r4H_inv d (by dsimp [d]; omega),mul_one]
  have he : (1-X^c)*(1-X^d) - (1-X^a)*(1-X^b) =
      r4Delta * (X:PowerSeries ℤ)^a := by
    have hc : c=a+3 := by dsimp [a,c]; omega
    have hd : d=a+50 := by dsimp [a,d]; omega
    have hbb : b=a+3+50 := by dsimp [a,b]; omega
    rw [hc,hd,hbb,r4Delta]
    simp only [pow_add]
    ring
  change A-B=r4Delta*(X^a*A*B)
  calc
    _ = A*(B*((1-X^c)*(1-X^d))) - B*(A*((1-X^a)*(1-X^b))) := by
      rw [ha,hb,mul_one,mul_one]
    _ = A*B*((1-X^c)*(1-X^d)-(1-X^a)*(1-X^b)) := by ring
    _ = _ := by rw [he]; ring

private theorem r4Partial_difference (N : ℕ) :
    ∃ D : PowerSeries ℤ, r4NN D ∧
      (∏ i ∈ Finset.range N, r4BlockA i) - (∏ i ∈ Finset.range N, r4BlockB i) =
        r4Delta*D := by
  induction N with
  | zero =>
    exact ⟨0,fun d => by simp,by simp⟩
  | succ N ih =>
    obtain ⟨D,hD,he⟩ := ih
    let A := ∏ i ∈ Finset.range N, r4BlockA i
    let B := ∏ i ∈ Finset.range N, r4BlockB i
    let Z : PowerSeries ℤ := X^(11+75*N)*r4BlockA N*r4BlockB N
    have hZ : r4NN Z :=
      r4NN_mul (r4NN_mul (r4NN_X _) (r4BlockA_nn N)) (r4BlockB_nn N)
    refine ⟨D*r4BlockA N+B*Z, r4NN_add (r4NN_mul hD (r4BlockA_nn N))
      (r4NN_mul (r4NN_partial r4BlockB r4BlockB_nn N) hZ), ?_⟩
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change A*r4BlockA N-B*r4BlockB N = _
    change A-B=r4Delta*D at he
    calc
      _ = (A-B)*r4BlockA N+B*(r4BlockA N-r4BlockB N) := by ring
      _ = _ := by rw [he,r4Block_difference]; dsimp [Z]; ring

private theorem r4G_dominates : r4NN (r4G ℤ r4AllowedA-r4G ℤ r4AllowedB) := by
  intro d
  rw [r4G_factorA,r4G_factorB]
  let C := r4G ℤ r4Common
  have hC : r4Low d C C := fun _ _ => rfl
  have ha := r4Low_mul hC (r4Prod_low r4BlockA r4BlockA_stable d) d le_rfl
  have hb := r4Low_mul hC (r4Prod_low r4BlockB r4BlockB_stable d) d le_rfl
  change 0 ≤ (C*r4Prod r4BlockA-C*r4Prod r4BlockB).coeff d
  rw [map_sub,ha,hb,← map_sub,← mul_sub]
  obtain ⟨D,hD,he⟩ := r4Partial_difference d
  rw [he,← mul_assoc]
  change 0 ≤ (r4G ℤ r4Common*r4Delta*D).coeff d
  rw [r4Common_cancel]
  exact r4NN_mul (fun j => r4G_nonneg _ j) hD d

private theorem r4G_pos_two_three (s : ℕ → Prop)
    (hs1 : ¬ s 1) (hs2 : s 2) (hs3 : s 3) (d : ℕ) (hd : d ≠ 1) :
    1 ≤ (r4G ℤ s).coeff d := by
  classical
  have hrep : ∃ x y : ℕ, x+y=d ∧ 2∣x ∧ 3∣y := by
    by_cases h : d%2=0
    · exact ⟨d,0,by simp,⟨d/2,by omega⟩,dvd_zero 3⟩
    · have hge : 3 ≤ d := by omega
      exact ⟨d-3,3,by omega,⟨(d-3)/2,by omega⟩,dvd_refl 3⟩
  obtain ⟨x,y,hxy,hx,hy⟩ := hrep
  have hx' : (r4Geom ℤ s 1).coeff x = 1 := by
    simp [r4Geom,hs2,PowerSeries.coeff_expand,hx]
  have hy' : (r4Geom ℤ s 2).coeff y = 1 := by
    simp [r4Geom,hs3,PowerSeries.coeff_expand,hy]
  have hzero : r4Geom ℤ s 0 = 1 := by simp [r4Geom,hs1]
  have hbase : 1 ≤ (∏ i ∈ Finset.range 3, r4Geom ℤ s i).coeff d := by
    have hprod : (∏ i ∈ Finset.range 3, r4Geom ℤ s i) =
        r4Geom ℤ s 1 * r4Geom ℤ s 2 := by
      change (∏ i ∈ Finset.range (2+1), r4Geom ℤ s i) = _
      rw [Finset.prod_range_succ]
      change (∏ i ∈ Finset.range (1+1), r4Geom ℤ s i)*r4Geom ℤ s 2 = _
      rw [Finset.prod_range_succ,Finset.prod_range_one,hzero,one_mul]
    rw [hprod,PowerSeries.coeff_mul]
    have hh := Finset.single_le_sum
      (s := Finset.HasAntidiagonal.antidiagonal d)
      (f := fun p : ℕ × ℕ => (r4Geom ℤ s 1).coeff p.1 *
        (r4Geom ℤ s 2).coeff p.2)
      (fun p _ => mul_nonneg (r4Geom_nonneg s 1 p.1) (r4Geom_nonneg s 2 p.2))
      (show (x,y) ∈ Finset.HasAntidiagonal.antidiagonal d from
        Finset.HasAntidiagonal.mem_antidiagonal.mpr hxy)
    simpa only [Prod.fst,Prod.snd,hx',hy',mul_one] using hh
  have h : ∀ N, 3 ≤ N → 1 ≤ (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact hbase
    | succ N hN ih => exact ih.trans (r4Geom_partial_mono s N d)
  rw [r4G,r4Prod_coeff _ (r4Geom_stable ℤ s) d (max d 3) (le_max_left _ _)]
  exact h (max d 3) (le_max_right _ _)

private theorem r4G_strict (d : ℕ) (hd : d ≠ 1) :
    1 ≤ (r4G ℤ r4AllowedA-X*r4G ℤ r4AllowedB).coeff d := by
  have h1 : r4AllowedB 1 := by rw [r4AllowedB_mod 1 (by decide)]; decide
  have h2 : r4AllowedB 2 := by rw [r4AllowedB_mod 2 (by decide)]; decide
  have h3 : r4AllowedB 3 := by rw [r4AllowedB_mod 3 (by decide)]; decide
  have hs : 1 ≤ (r4G ℤ r4AllowedB*(1-X)).coeff d := by
    rw [← pow_one (X:PowerSeries ℤ),r4G_remove_mul r4AllowedB 1 (by decide) h1]
    exact r4G_pos_two_three (fun k => r4AllowedB k ∧ k≠1)
      (fun h => h.2 rfl) ⟨h2,by decide⟩ ⟨h3,by decide⟩ d hd
  have hn := r4G_dominates d
  rw [show r4G ℤ r4AllowedA-X*r4G ℤ r4AllowedB =
      (r4G ℤ r4AllowedA-r4G ℤ r4AllowedB)+r4G ℤ r4AllowedB*(1-X) by ring,
    map_add]
  omega

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.Pending.JTPFormalPSPentagonal
theorem solution (n : ℕ) (hne0 : n ≠ 0) (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne4 : n ≠ 4) :
    ch04U (5 * n + 3) < 0 := by
  have hn : 3 ≤ n := by omega
  have hd : n-3 ≠ 1 := by omega
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4U ℤ) = r4U ℂ := by
    simp only [r4U,map_mul,r4P_map,r4G_map]
  let P : PowerSeries ℤ := r4G ℤ r4AllowedA-X*r4G ℤ r4AllowedB
  have he : r4Section3 (r4U ℂ) = PowerSeries.map f (-(X^3*P)) := by
    simp only [P,map_neg,map_mul,map_pow,map_sub,PowerSeries.map_X,r4G_map]
    exact r4U_section3
  have hc := congrArg (fun p : PowerSeries ℂ => p.coeff n) he
  simp only [r4Section3, PowerSeries.coeff_mk] at hc
  rw [← hmap,PowerSeries.coeff_map,PowerSeries.coeff_map] at hc
  have hh : (r4U ℤ).coeff (5*n+3) = (-(X^3*P)).coeff n := by
    change (((r4U ℤ).coeff (5*n+3):ℤ):ℂ) = (((-(X^3*P)).coeff n:ℤ):ℂ) at hc
    exact_mod_cast hc
  rw [r4U_coeff,hh,map_neg,PowerSeries.coeff_X_pow_mul',if_pos hn]
  have hp : 1 ≤ P.coeff (n-3) := r4G_strict (n-3) hd
  omega