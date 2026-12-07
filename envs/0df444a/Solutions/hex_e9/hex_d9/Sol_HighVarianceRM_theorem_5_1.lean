-- Prove2me | solution 1 for HighVarianceRM.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T06:08:18.127594+00:00
-- url     : https://prove2.me/submissions/67a272dd-480f-4f7e-8600-43f266f07aaf

import Mathlib

import Definitions.hex_df.hex_94.Def_HighVarianceRM_PolicyRun



open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace HighVarianceRM

theorem bernoulli_mgf_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Ω→ℕ) (hm : Measurable N)
    (h01 : ∀ ω, N ω=0 ∨ N ω=1) (t : ℝ) :
    mgf (fun ω => (N ω:ℝ)) P t = 1+(Real.exp t-1)*P.real {ω | N ω=1} := by
  let S : Set Ω := {ω | N ω=1}
  have hS : MeasurableSet S := (measurableSet_singleton (1:ℕ)).preimage hm
  let f := S.indicator (fun _ => Real.exp t-1)
  have E : (fun ω => Real.exp (t*(N ω:ℝ))) = fun ω => 1+f ω := by
    funext ω
    rcases h01 ω with h | h <;> simp [h,f,S]
  have hi : Integrable f P := (integrable_const (Real.exp t-1)).integrableOn.integrable_indicator hS
  unfold mgf
  rw [E,integral_add (integrable_const _) hi]
  dsimp only [f]
  rw [integral_indicator_const _ hS]
  simp [S,smul_eq_mul,mul_comm]

theorem bernoulli_sum_chernoff {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Fin T→Ω→ℕ) (hm : ∀ i, Measurable (N i))
    (hind : iIndepFun N P) (h01 : ∀ i ω,N i ω=0 ∨ N i ω=1)
    (cap : ℕ) (t : ℝ) (ht : 0≤t) :
    P.real {ω | cap ≤ ∑ i,N i ω} ≤
      Real.exp (-t*(cap:ℝ)+(Real.exp t-1)*∑ i,P.real {ω | N i ω=1}) := by
  let X (i : Fin T) (ω : Ω) : ℝ := N i ω
  let p (i : Fin T) : ℝ := P.real {ω | N i ω=1}
  have hX (i) : Measurable (X i) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm i)
  have hi : iIndepFun X P := hind.comp (fun (_ : Fin T) (n : ℕ) => (n:ℝ)) (fun _ => measurable_of_countable _)
  have hI (i : Fin T) : Integrable (fun ω => Real.exp (t*X i ω)) P := by
    refine Integrable.of_mem_Icc 1 (Real.exp t) ((measurable_const.mul (hX i)).exp.aemeasurable) ?_
    apply Filter.Eventually.of_forall
    intro ω
    have hh : 1≤Real.exp t := by simpa using Real.exp_le_exp.mpr ht
    rcases h01 i ω with h | h <;> simp [X,h,hh]
  have hsum : Integrable (fun ω => Real.exp (t*(∑ i,X i) ω)) P :=
    hi.integrable_exp_mul_sum hX (fun i (_ : i∈Finset.univ) => hI i)
  have Hset : {ω | cap≤∑ i,N i ω} = {ω | (cap:ℝ)≤(∑ i,X i) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,Finset.sum_apply,X,← Nat.cast_sum,Nat.cast_le]
  have HM : mgf (∑ i,X i) P t ≤ Real.exp ((Real.exp t-1)*∑ i,p i) := by
    rw [hi.mgf_sum hX,Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
    change mgf (fun ω => (N i ω:ℝ)) P t≤Real.exp ((Real.exp t-1)*p i)
    rw [bernoulli_mgf_exact (N i) (hm i) (h01 i)]
    linarith only [Real.add_one_le_exp ((Real.exp t-1)*p i)]
  rw [Hset]
  calc
    _ ≤ Real.exp (-t*(cap:ℝ))*mgf (∑ i,X i) P t := measure_ge_le_exp_mul_mgf _ ht hsum
    _ ≤ Real.exp (-t*(cap:ℝ))*Real.exp ((Real.exp t-1)*∑ i,p i) :=
      mul_le_mul_of_nonneg_left HM (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem log_rational_bernstein (θ : ℝ) (h0 : 0<θ) (h1 : θ≤1) :
    (3/2)*(1-θ)^2/(2*θ+1) ≤ -Real.log θ-1+θ := by
  let f (x : ℝ) := -Real.log x-1+x-(3/2)*(1-x)^2/(2*x+1)
  have H (x : ℝ) (hx : x∈Set.Icc θ 1) :
      HasDerivAt f (-((1-x)^3/(x*(2*x+1)^2))) x := by
    have hxp := h0.trans_le hx.1
    have hn : 2*x+1≠0 := by positivity
    have hxid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have ha := ((Real.hasDerivAt_log hxp.ne').neg.sub_const 1).add hxid
    have hb := (((hasDerivAt_const x (1:ℝ)).sub hxid).pow 2).const_mul (3/2)
    have hc := (hxid.const_mul 2).add_const 1
    have hd := ha.sub (hb.div hc hn)
    convert hd using 1 <;> first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hxp.ne',hn] <;> ring)
  have hp : AntitoneOn f (Set.Icc θ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc θ 1)
      (fun x hx => (H x hx).continuousAt.continuousWithinAt)
      (fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hmem := interior_subset hx
        rw [(H x hmem).deriv]
        exact neg_nonpos.mpr (div_nonneg (pow_nonneg (sub_nonneg.mpr hmem.2) _) (by
          exact mul_nonneg (h0.le.trans hmem.1) (sq_nonneg _))))
  have E := hp ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1
  have F : f 1=0 := by dsimp [f]; norm_num
  rw [F] at E
  exact sub_nonneg.mp E

theorem b1_full {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] {T : ℕ} (I : Instance R J T)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) (i : R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : Fin T → Ω → ℕ) (hNm : ∀ t, Measurable (N t)) (hind : iIndepFun N P)
    (hN01 : ∀ t ω, N t ω = 0 ∨ N t ω = 1)
    (hNp : ∀ t, P.real {ω | N t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) :
    P.real {ω | I.c i ≤ ∑ t, N t ω} ≤
      Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  have hmin : I.cmin≤(I.c i:ℝ) := by
    unfold Instance.cmin
    exact_mod_cast Finset.inf'_le I.c (Finset.mem_univ i)
  have hsum : (∑ t,P.real {ω | N t ω=1})≤θ*(I.c i:ℝ) := by
    simp_rw [hNp]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hy.capacity i) hθ0
  by_cases h : θ=0
  · have H := bernoulli_sum_chernoff N hNm hind hN01 (I.c i) (3/2) (by norm_num)
    refine H.trans (Real.exp_le_exp.mpr ?_)
    rw [h] at hsum ⊢
    have U := mul_nonpos_of_nonneg_of_nonpos (show 0≤Real.exp (3/2)-1 by
      exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤3/2))) (by simpa using hsum)
    simp only [sub_zero,one_pow,mul_one,zero_mul,zero_add,div_one]
    linarith only [hmin,U]
  · have hθ : 0<θ := lt_of_le_of_ne hθ0 (Ne.symm h)
    let t := -Real.log θ
    have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ1)
    have hE : Real.exp t=1/θ := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hθ,one_div]
    have Hp : 0≤Real.exp t-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ht)
    refine (bernoulli_sum_chernoff N hNm hind hN01 (I.c i) t ht).trans (Real.exp_le_exp.mpr ?_)
    have HB := log_rational_bernstein θ hθ hθ1
    let B : ℝ := (3/2)*(1-θ)^2/(2*θ+1)
    have hB : 0≤B := by dsimp [B]; positivity
    calc
      _ ≤ -t*(I.c i:ℝ)+(Real.exp t-1)*(θ*(I.c i:ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum Hp) _
      _ = -(-Real.log θ-1+θ)*(I.c i:ℝ) := by rw [hE]; dsimp [t]; field_simp [hθ.ne']; ring
      _ ≤ -B*(I.c i:ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg HB) (Nat.cast_nonneg _)
      _ ≤ -B*I.cmin := mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hB)
      _ = _ := by dsimp [B]; ring

#print axioms b1_full
end HighVarianceRM

open MeasureTheory ProbabilityTheory

namespace HighVarianceRM

theorem availability_from_demand_and_tail {R J : Type*} [Fintype R] [Nonempty R] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    (hθ0 : 0≤θ) (hθ1 : θ≤1) {y : Fin T→J→ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (t : Fin T) (j : J) (hN : ∀ i k, Measurable (run.N i k))
    (hD : P.real {ω | ∀ i ∈ I.A j, ∑ k,run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω})
    (hTail : ∀ i, P.real {ω | I.c i ≤ ∑ k,run.N i k ω} ≤
      Real.exp (-((3/2)*(1-θ)^2*I.cmin/(2*θ+1)))) :
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} ∧
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} =
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ≤
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) ≤
      1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((1 - θ) ^ 2 * I.cmin / 2)) ≤
      1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  classical
  let S (i : R) : Set Ω := {ω | I.c i ≤ ∑ k,run.N i k ω}
  let U : Set Ω := ⋃ i ∈ I.A j,S i
  have E : U = {ω | ∃ i∈I.A j,I.c i ≤ ∑ k,run.N i k ω} := by
    ext ω
    simp [U,S]
  have C : Uᶜ = {ω | ∀ i ∈ I.A j,∑ k,run.N i k ω < I.c i} := by
    rw [E]
    ext ω
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_exists,not_and,not_le]
  have hS (i : R) : MeasurableSet (S i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ => hN i k)
  have hU : MeasurableSet U := by
    dsimp [U]
    exact MeasurableSet.biUnion (I.A j).countable_toSet (fun i _ => hS i)
  have q : 0≤I.cmin := Nat.cast_nonneg _
  have hL : 0≤I.L := Nat.cast_nonneg _
  have Lcard : ((I.A j).card:ℝ)≤I.L := by
    unfold Instance.L
    exact_mod_cast Finset.le_sup (f := fun j => (I.A j).card) (Finset.mem_univ j)
  let A := (1-θ)^2*I.cmin
  let B := (3/2)*(1-θ)^2*I.cmin/(2*θ+1)
  have hA : 0≤A := mul_nonneg (sq_nonneg _) q
  refine ⟨hD,?_,?_,?_,?_⟩
  · rw [← C,← E,measureReal_compl hU]
    simp
  · rw [← E]
    exact sub_le_sub_left (measureReal_biUnion_finset_le (μ := P) (I.A j) S) _
  · apply sub_le_sub_left
    calc
      _ ≤ ∑ _i ∈ I.A j,Real.exp (-B) := Finset.sum_le_sum (fun i _ => hTail i)
      _ = ((I.A j).card:ℝ)*Real.exp (-B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right Lcard (Real.exp_pos (-B)).le
  · apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ hL
    apply Real.exp_le_exp.mpr
    change -B ≤ -(A/2)
    apply neg_le_neg
    suffices H : A / 2 ≤ (3/2)*A/(2*θ+1) by
      simpa only [B, A, mul_assoc] using H
    apply (le_div_iff₀ (show 0<2*θ+1 by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (show 2*θ+1≤3 by linarith) (show 0≤A/2 by positivity)
    linarith only [H]

#print axioms availability_from_demand_and_tail
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_path {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (ω : Ω) (i : R) (n : ℕ) (hn : n ≤ T) :
    I.c i ≤ run.X ω n i + ∑ k : Fin T, if k.val < n then run.N i k ω else 0 := by
  classical
  induction n with
  | zero => simp [PolicyRun.X]
  | succ n ih =>
    have h : n < T := by omega
    let t : Fin T := ⟨n,h⟩
    have hs : (∑ k : Fin T, if k.val < n+1 then run.N i k ω else 0) =
        (∑ k : Fin T, if k.val < n then run.N i k ω else 0) + run.N i t ω := by
      have hsingle : (∑ k : Fin T, if k = t then run.N i k ω else 0) = run.N i t ω := by
        rw [Finset.sum_eq_single t (by intro k hk hkt; simp [hkt]) (by simp)]
        simp
      rw [← hsingle]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkt : k = t
      · subst k
        simp [t]
      · have hv : k.val ≠ n := fun he => hkt (Fin.ext he)
        by_cases hk : k.val < n
        · have hk' : k.val < n+1 := by omega
          simp [hk,hk',hkt]
        · have hk' : ¬ k.val < n+1 := by omega
          simp [hk,hk',hkt]
    have hstep : run.X ω n i ≤ run.X ω (n+1) i + run.N i t ω := by
      rw [PolicyRun.X]
      simp only [dif_pos h]
      by_cases ha : run.avail t (run.req t ω) ω = true ∧ I.Servable (run.X ω n) (run.req t ω)
      · rw [if_pos ha]
        by_cases hi : i ∈ I.A (run.req t ω)
        · simp [Instance.consume,PolicyRun.N,hi,ha.1,t] at *
          omega
        · have hi' : i ∉ I.A (run.req ⟨n,h⟩ ω) := hi
          simp [Instance.consume,hi']
      · rw [if_neg ha]
        omega
    rw [hs]
    have hh := ih (by omega)
    omega

#print axioms dom_path
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace HighVarianceRM

private theorem dom_indicators {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (i : R) :
    (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0 := by
  classical
  let g : J × (J → Bool) → ℕ := fun p => if i ∈ I.A p.1 ∧ p.2 p.1 = true then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have hslice (t : Fin T) : Measurable (fun ω => (run.req t ω, fun j => run.avail t j ω)) :=
    (run.measurable_req t).prodMk (measurable_pi_lambda _ (run.measurable_avail t))
  refine ⟨fun t => hg.comp (hslice t), run.indep_slices.comp (fun _ => g) (fun _ => hg), ?_, ?_⟩
  · intro t ω
    unfold PolicyRun.N
    split <;> simp
  · intro t
    let E (j : J) : Set Ω := if i ∈ I.A j then
      {ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true} else ∅
    have hE (j : J) : MeasurableSet (E j) := by
      by_cases hj : i ∈ I.A j
      · simp only [E,if_pos hj]
        exact ((run.measurable_req t) (measurableSet_singleton j)).inter
          ((run.measurable_avail t j) (measurableSet_singleton true))
      · simp [E,hj]
    have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) E := by
      intro a _ b _ hab
      apply Set.disjoint_left.mpr
      intro ω ha hb
      by_cases hia : i ∈ I.A a <;> by_cases hib : i ∈ I.A b <;>
        simp [E,hia,hib] at ha hb
      exact hab (ha.1.symm.trans hb.1)
    have hUnion : {ω | run.N i t ω = 1} = ⋃ j ∈ (Finset.univ : Finset J), E j := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_univ]
      unfold PolicyRun.N
      constructor
      · intro hh
        split at hh
        · rename_i h
          exact ⟨run.req t ω, by simp [E,h.1,h.2]⟩
        · omega
      · rintro ⟨j,hj⟩
        by_cases hi : i ∈ I.A j
        · simp [E,hi] at hj
          simp [hj.1,hi,hj.2]
        · simp [E,hi] at hj
    have hm (j : J) : P.real (E j) = θ * (if i ∈ I.A j then y t j else 0) := by
      by_cases hi : i ∈ I.A j
      · have hind := (run.indep_req_avail t).comp measurable_id (measurable_pi_apply j)
        have hprod := hind.measure_inter_preimage_eq_mul {j} {true}
          (measurableSet_singleton j) (measurableSet_singleton true)
        have hr : P.real ({ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true}) =
            P.real {ω | run.req t ω = j} * P.real {ω | run.avail t j ω = true} := by
          exact (congrArg ENNReal.toReal hprod).trans ENNReal.toReal_mul
        rw [show E j = _ from if_pos hi,hr,run.law_req,run.law_avail,if_pos hi]
        by_cases hz : I.lam t j = 0
        · have hyz : y t j = 0 := le_antisymm (hz ▸ hy.le_lam t j) (hy.nonneg t j)
          simp [hz,hyz]
        · field_simp
      · simp [E,hi]
    rw [hUnion,measureReal_biUnion_finset hdis (fun j _ => hE j),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hm j)

#print axioms dom_indicators
end HighVarianceRM

namespace HighVarianceRM

/-- **Demand dominates capacity consumption.** Bai et al., *Fluid Approximations for Revenue
Management under High-Variance Demand*, Management Science, doi:10.1287/mnsc.2023.4769, App. B,
display before Lemma B.1, p. 22.

For every resource `i`, the demand indicators `(N_it)_t` are measurable, independent and
`{0, 1}`-valued, with `P{N_it = 1} = θ ∑_j 1(i ∈ A_j) y_jt`; and for all `t`, `j`,
`P{∑_k N_ik < c_i ∀ i ∈ A_j} ≤ P{G_jt = 1}`.

**Formalization Note** The sum in the event runs over all `T` periods, as printed. `θ` ranges over
`[0, 1]` (the paper: `(0, 1)`) and `y` over feasible solutions (the paper: an optimal one).
Measurability is stated so that Lemma B.1 applies to `N`. -/
theorem demand_dominates_capacity {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (run : PolicyRun I θ y P) :
    (∀ i : R, (∀ t, Measurable (run.N i t)) ∧ iIndepFun (run.N i) P ∧
      (∀ t ω, run.N i t ω = 0 ∨ run.N i t ω = 1) ∧
      ∀ t, P.real {ω | run.N i t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) ∧
    ∀ (t : Fin T) (j : J),
      P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} := by
  classical
  refine ⟨dom_indicators I hy run, ?_⟩
  intro t j
  apply measureReal_mono (h₂ := by finiteness)
  intro ω hω
  change I.Servable (run.X ω t) j
  intro i hi
  have hp := dom_path I run ω i t.val t.isLt.le
  have hsum : (∑ k : Fin T, if k.val < t.val then run.N i k ω else 0) ≤
      ∑ k : Fin T, run.N i k ω := by
    apply Finset.sum_le_sum
    intro k _
    split <;> omega
  have hlt : (∑ k, run.N i k ω) < I.c i := hω i hi
  omega

#print axioms demand_dominates_capacity
end HighVarianceRM

open MeasureTheory ProbabilityTheory

namespace HighVarianceRM

/-- **Lower bound on the availability probability.** Bai et al., *Fluid Approximations for Revenue
Management under High-Variance Demand*, Management Science, doi:10.1287/mnsc.2023.4769, proof of
Theorem 5.1, first display, p. 23, the whole chain:
`P{G_jt = 1} ≥ P{∑_k N_ik < c_i ∀ i ∈ A_j} = 1 - P{∃ i ∈ A_j, ∑_k N_ik ≥ c_i}
≥ 1 - ∑_{i ∈ A_j} P{∑_k N_ik ≥ c_i} ≥ 1 - L exp(-(3/2)(1 - θ)² c_min / (2θ + 1))
≥ 1 - L exp(-(1 - θ)² c_min / 2)`.

**Formalization Note** The links are the five conjuncts, in the printed order; the last two compare
the bounds. `N` is the demand indicator of the run. `θ` ranges over `[0, 1]` (the paper: `(0, 1)`)
and `y` over feasible solutions (the paper: an optimal one). -/
theorem availability_lower_bound_proof {R J : Type*} [Fintype R] [Nonempty R] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)
    (t : Fin T) (j : J) :
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} ≤ P.real {ω | run.G t j ω} ∧
    P.real {ω | ∀ i ∈ I.A j, ∑ k, run.N i k ω < I.c i} =
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ≤
      1 - P.real {ω | ∃ i ∈ I.A j, I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) ≤
      1 - ∑ i ∈ I.A j, P.real {ω | I.c i ≤ ∑ k, run.N i k ω} ∧
    1 - I.L * Real.exp (-((1 - θ) ^ 2 * I.cmin / 2)) ≤
      1 - I.L * Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  obtain ⟨hlaw, hpath⟩ := demand_dominates_capacity I hθ0 hθ1 hy run
  refine availability_from_demand_and_tail I hθ0 hθ1 run t j
    (fun i => (hlaw i).1) (hpath t j) ?_
  intro i
  obtain ⟨hm, hi, h01, hp⟩ := hlaw i
  exact b1_full I hθ0 hθ1 hy i (run.N i) hm hi h01 hp


end HighVarianceRM




open scoped BigOperators Classical

namespace HighVarianceRM

private theorem telescoping_prefix_bound (N : ℕ) (g v : ℕ → ℝ)
    (step : ∀ t < N, g t + v (t + 1) ≤ v t) :
    (∑ t ∈ Finset.range N, g t) + v N ≤ v 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h1 := step n (Nat.lt_succ_self n)
    have h2 := ih (fun t ht => step t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    linarith only [h1,h2]

theorem bellman_horizon_reduction {R J : Type*} [Fintype J] {T : ℕ} (I : Instance R J T)
    (reward potential : ℕ → ℝ) (start : potential 0 = I.J1)
    (finish : potential T = 0)
    (step : ∀ t<T, reward t + I.rho t * potential (t + 1) ≤ potential t) :
    (∑ t ∈ Finset.range T, I.surv t * reward t) ≤ I.J1 := by
  have nonneg (t : ℕ) : 0 ≤ I.surv t := by
    exact Finset.sum_nonneg fun k _ => I.pD_nonneg k
  have mono (t : ℕ) : I.surv (t+1) ≤ I.surv t := by
    unfold Instance.surv
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    · exact fun k _ _ => I.pD_nonneg k
  have link (t : ℕ) : I.surv t * I.rho t = I.surv (t+1) := by
    by_cases h : I.surv t=0
    · have h' : I.surv (t+1)=0 := le_antisymm (h ▸ mono t) (nonneg _)
      simp [h,h']
    · unfold Instance.rho
      field_simp [h]
  have surv0 : I.surv 0 = 1 := by
    simpa [Instance.surv] using I.pD_sum
  have hh (t : ℕ) (ht : t<T) :
      I.surv t * reward t + I.surv (t+1)*potential (t+1) ≤ I.surv t * potential t := by
    have H := mul_le_mul_of_nonneg_left (step t ht) (nonneg t)
    rwa [mul_add, ← mul_assoc, link] at H
  have H := telescoping_prefix_bound T (fun t => I.surv t * reward t)
    (fun t => I.surv t * potential t) hh
  simpa only [finish, mul_zero, add_zero, start, surv0, one_mul] using H

#print axioms bellman_horizon_reduction
end HighVarianceRM

open scoped Classical

namespace HighVarianceRM

theorem universal_fluid_attains_maximum {R J : Type*} [Fintype J] {T : ℕ}
    (I : Instance R J T) : ∃ y, I.IsOptimal y := by
  let L : (Fin T → J → ℝ) := fun _ _ => 0
  let S : Set (Fin T → J → ℝ) := Set.Icc L I.lam ∩
    ⋂ i : R, {y | ∑ t, ∑ j, (if i ∈ I.A j then y t j else 0) ≤ (I.c i : ℝ)}
  have cf (i : R) : Continuous (fun y : Fin T → J → ℝ =>
      ∑ t, ∑ j, if i ∈ I.A j then y t j else 0) := by
    refine continuous_finsetSum _ (fun t _ => continuous_finsetSum _ (fun j _ => ?_))
    split
    · exact (continuous_apply j).comp (continuous_apply t)
    · exact continuous_const
  have cl : IsClosed (⋂ i : R, {y : Fin T → J → ℝ |
      ∑ t, ∑ j, (if i ∈ I.A j then y t j else 0) ≤ (I.c i : ℝ)}) :=
    isClosed_iInter fun i => isClosed_le (cf i) continuous_const
  have hc : IsCompact S := isCompact_Icc.inter_right cl
  have iffS (y : Fin T → J → ℝ) : y ∈ S ↔ I.Feasible y := by
    constructor
    · rintro ⟨⟨hl,hu⟩,hr⟩
      exact ⟨hl, fun i => Set.mem_iInter.mp hr i, hu⟩
    · intro h
      exact ⟨⟨h.nonneg,h.le_lam⟩,Set.mem_iInter.mpr h.capacity⟩
  have hL : L ∈ S := (iffS _).mpr ⟨fun _ _ => le_rfl,fun i => by
    simpa [L] using (Nat.cast_nonneg (α:=ℝ) (I.c i)),I.lam_nonneg⟩
  have hf : Continuous (I.objective) := by
    unfold Instance.objective
    refine continuous_finsetSum _ (fun t _ => continuous_finsetSum _ (fun j _ => ?_))
    exact continuous_const.mul ((continuous_apply j).comp (continuous_apply t))
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨L,hL⟩ hf.continuousOn
  refine ⟨y, (iffS _).mp hy, ?_⟩
  intro z hz
  exact hmax ((iffS _).mpr hz)

theorem optimal_weight_nonneg {R J : Type*} [Fintype J] {T : ℕ}
    (I : Instance R J T) (y : Fin T → J → ℝ) (hy : I.IsOptimal y)
    (t : Fin T) (j : J) : 0 ≤ I.f j * I.surv t * y t j := by
  classical
  let z : Fin T → J → ℝ := fun s k => if s=t ∧ k=j then 0 else y s k
  have hzy (s : Fin T) (k : J) : z s k ≤ y s k := by
    dsimp [z]
    split
    · exact hy.1.nonneg s k
    · rfl
  have hz : I.Feasible z := by
    refine ⟨?_,?_,fun s k => (hzy s k).trans (hy.1.le_lam s k)⟩
    · intro s k
      dsimp [z]
      split
      · rfl
      · exact hy.1.nonneg s k
    · intro i
      refine le_trans (Finset.sum_le_sum (fun s _ =>
        Finset.sum_le_sum (fun k _ => ?_))) (hy.1.capacity i)
      split
      · exact hzy s k
      · rfl
  have diff : I.objective y - I.objective z = I.f j * I.surv t * y t j := by
    unfold Instance.objective
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single t]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [z]
      · intro k _ hkj
        simp [z,hkj]
      · simp
    · intro s _ hst
      simp [z,hst]
    · simp
  linarith only [hy.2 z hz,diff]

#print axioms universal_fluid_attains_maximum
#print axioms optimal_weight_nonneg
end HighVarianceRM

open scoped Classical

namespace HighVarianceRM

theorem policy_tuning {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] {T : ℕ}
    (I : Instance R J T) (hc : ∀ i, 1 ≤ I.c i) :
    0 ≤ I.theta ∧ I.theta ≤ 1 ∧
    Real.exp (-((1-I.theta)^2 * I.cmin / 2)) = 1 / I.cmin ∧
    1 - Real.sqrt (2 * Real.log I.cmin / I.cmin) - I.L / I.cmin ≤
      I.theta * (1 - I.L * Real.exp (-((1-I.theta)^2 * I.cmin / 2))) := by
  have hc' : 1 ≤ I.cmin := by
    unfold Instance.cmin
    have hn : (1:ℕ) ≤ Finset.univ.inf' Finset.univ_nonempty I.c := by
      apply Finset.le_inf'
      intro i _
      exact hc i
    exact_mod_cast hn
  have C : 0 < I.cmin := lt_of_lt_of_le zero_lt_one hc'
  have Q : 0 ≤ 2 * Real.log I.cmin / I.cmin := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hc')) C.le
  have loghalf : Real.log I.cmin ≤ I.cmin/2 := by
    have H := Real.log_le_sub_one_of_pos (show 0<I.cmin/2 by positivity)
    have H₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have eq1 : I.cmin = (I.cmin/2)*2 := by ring
    calc
      Real.log I.cmin = Real.log (I.cmin/2) + Real.log 2 := by
        conv_lhs => rw [eq1]
        exact Real.log_mul (by positivity) (by norm_num)
      _ ≤ I.cmin/2 := by linarith
  have qle : 2 * Real.log I.cmin / I.cmin ≤ 1 := by
    apply (div_le_iff₀ C).mpr
    linarith
  have root_le : Real.sqrt (2 * Real.log I.cmin / I.cmin) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt qle
  have root_nonneg := Real.sqrt_nonneg (2 * Real.log I.cmin / I.cmin)
  have theta0 : 0≤I.theta := by
    unfold Instance.theta
    linarith
  have theta1 : I.theta≤1 := by
    unfold Instance.theta
    linarith
  have he : (1-I.theta)^2 * I.cmin / 2 = Real.log I.cmin := by
    have h : 1-I.theta = Real.sqrt (2 * Real.log I.cmin / I.cmin) := by
      unfold Instance.theta
      ring
    rw [h, Real.sq_sqrt Q]
    field_simp [C.ne']
    <;> ring
  have Exp : Real.exp (-((1-I.theta)^2 * I.cmin / 2)) = 1 / I.cmin := by
    rw [he, Real.exp_neg, Real.exp_log C, one_div]
  refine ⟨theta0,theta1,Exp,?_⟩
  have Ldiv : 0 ≤ I.L / I.cmin := div_nonneg (Nat.cast_nonneg _) C.le
  have H := mul_le_mul_of_nonneg_right theta1 Ldiv
  rw [Exp, mul_one_div, mul_sub, mul_one]
  change I.theta - I.L / I.cmin ≤ I.theta - I.theta * (I.L / I.cmin)
  linarith

#print axioms policy_tuning
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM

theorem revenue_sum_of_measurable_events {R J : Type*} [Fintype J] [MeasurableSpace J]
    {T : ℕ} (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P)
    (hE : ∀ t j, MeasurableSet {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω}) :
    run.JApp = ∑ t, ∑ j, I.f j *
      P.real {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
        run.req t ω = j ∧ run.G t j ω} := by
  let E (t : Fin T) (j : J) : Set Ω := {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω}
  let term (t : Fin T) (j : J) : Ω → ℝ := (E t j).indicator (fun _ => I.f j)
  have hc (t : Fin T) (j : J) : Integrable (term t j) P :=
    (integrable_const _).indicator (hE t j)
  have hsum (t : Fin T) : Integrable (fun ω => ∑ j, term t j ω) P :=
    integrable_finsetSum _ (fun j _ => hc t j)
  have rev (ω : Ω) : run.revenue ω = ∑ t,∑ j, term t j ω := by
    unfold PolicyRun.revenue
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : t ≤ run.D ω ∧ run.avail t j ω = true ∧ run.req t ω = j ∧ run.G t j ω <;>
      simp [term, E, Set.indicator, h]
  unfold PolicyRun.JApp
  simp only [rev]
  rw [integral_finsetSum _ (fun t _ => hsum t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_finsetSum _ (fun j _ => hc t j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [show term t j = _ from rfl, integral_indicator_const _ (hE t j)]
  simp [smul_eq_mul, E, mul_comm]

theorem revenue_bound_of_event_formula {R J : Type*} [Fintype J] [MeasurableSpace J]
    [Fintype R] [Nonempty R] {T : ℕ} (I : Instance R J T) {θ : ℝ}
    {y : Fin T → J → ℝ} (hy : I.IsOptimal y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (hθ : 0 ≤ θ)
    (hE : ∀ t j, MeasurableSet {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω})
    (hfactor : ∀ t j, P.real {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω} =
       I.surv t * (θ * y t j) * P.real {ω | run.G t j ω})
    (hbound : ∀ t j, 1-I.L*Real.exp (-((1-θ)^2*I.cmin/2)) ≤ P.real {ω | run.G t j ω}) :
    θ * (1-I.L*Real.exp (-((1-θ)^2*I.cmin/2))) * I.objective y ≤ run.JApp := by
  rw [revenue_sum_of_measurable_events I run hE]
  unfold Instance.objective
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun j _ => ?_))
  rw [hfactor]
  have hw := optimal_weight_nonneg I y hy t j
  have H := mul_le_mul_of_nonneg_left (hbound t j) (mul_nonneg hθ hw)
  convert H using 1 <;> ring

#print axioms revenue_sum_of_measurable_events
#print axioms revenue_bound_of_event_formula
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM

private theorem factor_real {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} {f : Ω → A} {g : Ω → B} (h : IndepFun f g P)
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  exact (congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul s t hs ht)).trans
    ENNReal.toReal_mul

theorem policy_survival_probability {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) : P.real {ω | t ≤ run.D ω} = I.surv t := by
  let L : Finset (Fin T) := Finset.univ.filter (fun k : Fin T => t ≤ k)
  let E (k : Fin T) : Set Ω := {ω | run.D ω = k}
  have hE (k : Fin T) : MeasurableSet (E k) :=
    run.measurable_D (measurableSet_singleton k)
  have hDis : Set.PairwiseDisjoint (↑L) E := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.symm.trans hj)
  have hU : {ω | t ≤ run.D ω} = ⋃ k ∈ L, E k := by
    ext ω
    simp [L,E]
  rw [hU, measureReal_biUnion_finset hDis (fun k _ => hE k)]
  unfold Instance.surv
  exact Finset.sum_congr rfl (fun k _ => run.law_D k)

theorem policy_checkout_probability {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} (hy : I.Feasible y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) (j : J) :
    P.real {ω | run.avail t j ω = true ∧ run.req t ω = j} = θ * y t j := by
  have H := factor_real ((run.indep_req_avail t).comp measurable_id (measurable_pi_apply j))
    (measurableSet_singleton j) (measurableSet_singleton true)
  change P.real ({ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true}) =
    P.real {ω | run.req t ω = j} * P.real {ω | run.avail t j ω = true} at H
  rw [show {ω | run.avail t j ω = true ∧ run.req t ω = j} =
      {ω | run.req t ω = j} ∩ {ω | run.avail t j ω = true} from by
        ext ω; exact and_comm, H,run.law_req,run.law_avail]
  by_cases hz : I.lam t j = 0
  · have hyz : y t j = 0 := le_antisymm (hz ▸ hy.le_lam t j) (hy.nonneg t j)
    simp [hz,hyz]
  · field_simp

theorem policy_sale_event_properties {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} (hy : I.Feasible y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) (t : Fin T) (j : J)
    (flag : (Fin T → J × (J → Bool)) → Bool)
    (hflag : ∀ ω, flag (fun k => (run.req k ω,fun a => run.avail k a ω)) = true ↔ run.G t j ω)
    (hind : IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω))
      (fun ω => flag (fun k => (run.req k ω,fun a => run.avail k a ω))) P) :
    MeasurableSet {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω} ∧
    P.real {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω} =
       I.surv t * (θ * y t j) * P.real {ω | run.G t j ω} := by
  let trace (ω : Ω) (k : Fin T) : J × (J → Bool) :=
    (run.req k ω,fun a => run.avail k a ω)
  let B : Set (J × (J → Bool)) := {p | p.2 j = true ∧ p.1 = j}
  let BC : Set (Fin T → J × (J → Bool)) := {p | p t ∈ B ∧ flag p = true}
  have htrace : Measurable trace :=
    measurable_pi_lambda _ (fun k => (run.measurable_req k).prodMk
      (measurable_pi_lambda _ (run.measurable_avail k)))
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  have hBC : MeasurableSet BC := Set.to_countable BC |>.measurableSet
  let E : Set Ω := {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
       run.req t ω = j ∧ run.G t j ω}
  have hE₁ : E = run.D ⁻¹' Set.Ici t ∩ trace ⁻¹' BC := by
    ext ω
    simp [E, BC, B, trace, hflag, and_assoc]
  have hE₂ : trace ⁻¹' BC = (fun ω => trace ω t) ⁻¹' B ∩ (flag ∘ trace) ⁻¹' {true} := by
    rfl
  change MeasurableSet E ∧ P.real E = _
  refine ⟨?_,?_⟩
  · rw [hE₁]
    exact (run.measurable_D measurableSet_Ici).inter (htrace hBC)
  · have hind' : IndepFun (fun ω => trace ω t) (flag ∘ trace) P := hind
    rw [hE₁, factor_real run.indep_D measurableSet_Ici hBC, hE₂,
      factor_real hind' hB (measurableSet_singleton true)]
    have hG : (flag ∘ trace) ⁻¹' {true} = {ω | run.G t j ω} := by
      ext ω
      exact hflag ω
    rw [hG]
    change P.real {ω | t ≤ run.D ω} *
      (P.real {ω | run.avail t j ω = true ∧ run.req t ω = j} * P.real {ω | run.G t j ω}) = _
    rw [policy_survival_probability I run t, policy_checkout_probability I hy run t j]
    ring

#print axioms policy_survival_probability
#print axioms policy_checkout_probability
#print axioms policy_sale_event_properties
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM
universe uProb

theorem theorem_5_1_from_verified_bounds {R J : Type*} [Fintype R] [Nonempty R]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {T : ℕ} (I : Instance R J T) (hc : ∀ i, 1 ≤ I.c i)
    (hDP : ∀ {y : Fin T → J → ℝ} {Ω : Type uProb} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I I.theta y P), run.JApp ≤ I.J1)
    (hE : ∀ {y : Fin T → J → ℝ}, I.Feasible y → ∀ {Ω : Type uProb} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I I.theta y P) (t : Fin T) (j : J),
      MeasurableSet {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
        run.req t ω = j ∧ run.G t j ω} ∧
      P.real {ω | t ≤ run.D ω ∧ run.avail t j ω = true ∧
        run.req t ω = j ∧ run.G t j ω} =
        I.surv t * (I.theta * y t j) * P.real {ω | run.G t j ω})
    (hA : ∀ {y : Fin T → J → ℝ}, I.Feasible y → ∀ {Ω : Type uProb} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I I.theta y P) (t : Fin T) (j : J),
      1 - I.L * Real.exp (-((1-I.theta)^2 * I.cmin / 2)) ≤ P.real {ω | run.G t j ω}) :
    (∃ y, I.IsOptimal y) ∧
      ∀ y, I.IsOptimal y →
        ∀ {Ω : Type uProb} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (run : PolicyRun I I.theta y P),
          run.JApp ≤ I.J1 ∧
            (1 - Real.sqrt (2 * Real.log I.cmin / I.cmin) - I.L / I.cmin) * I.objective y ≤
              run.JApp := by
  refine ⟨universal_fluid_attains_maximum I,?_⟩
  intro y hy Ω _ P _ run
  obtain ⟨h0,_,_,hTune⟩ := policy_tuning I hc
  refine ⟨hDP run,?_⟩
  have obj : 0 ≤ I.objective y := by
    exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ =>
      optimal_weight_nonneg I y hy t j
  have lower := revenue_bound_of_event_formula I hy run h0
    (fun t j => (hE hy.1 run t j).1) (fun t j => (hE hy.1 run t j).2) (hA hy.1 run)
  exact (mul_le_mul_of_nonneg_right hTune obj).trans lower

#print axioms theorem_5_1_from_verified_bounds
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM

noncomputable def capacity_on_slices {R J : Type*} [Fintype J] {T : ℕ} (I : Instance R J T)
    (u : Fin T → J × (J → Bool)) : ℕ → R → ℕ
  | 0 => I.c
  | n+1 =>
    if h : n < T then
      let p := u ⟨n,h⟩
      if p.2 p.1 = true ∧ I.Servable (capacity_on_slices I u n) p.1 then
        I.consume (capacity_on_slices I u n) p.1
      else capacity_on_slices I u n
    else capacity_on_slices I u n

theorem capacity_on_slices_prefix {R J : Type*} [Fintype J] {T : ℕ}
    (I : Instance R J T) (u v : Fin T → J × (J → Bool)) (n : ℕ)
    (h : ∀ k : Fin T, k.val < n → u k = v k) :
    capacity_on_slices I u n = capacity_on_slices I v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    by_cases hn : n < T
    · have hnow := h ⟨n,hn⟩ (Nat.lt_succ_self n)
      simp only [capacity_on_slices, dif_pos hn, hnow, hp]
    · simp only [capacity_on_slices, dif_neg hn, hp]

theorem capacity_on_slices_eq {R J : Type*} [Fintype J] [MeasurableSpace J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (ω : Ω) (n : ℕ) :
    capacity_on_slices I (fun k => (run.req k ω,fun a => run.avail k a ω)) n = run.X ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [capacity_on_slices, PolicyRun.X, ih]

theorem capacity_independent_current {R J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (t : Fin T) (j0 : J) :
    IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω)) (fun ω => run.X ω t) P := by
  let S : Finset (Fin T) := {t}
  let U : Finset (Fin T) := Finset.univ.filter (fun k : Fin T => k.val < t.val)
  let slice (k : Fin T) (ω : Ω) : J × (J → Bool) :=
    (run.req k ω,fun a => run.avail k a ω)
  have disjoint : Disjoint S U := by simp [S,U]
  have hslice (k : Fin T) : Measurable (slice k) :=
    (run.measurable_req k).prodMk (measurable_pi_lambda _ (run.measurable_avail k))
  let eval : ((i : S) → J × (J → Bool)) → J × (J → Bool) := fun a => a ⟨t,by simp [S]⟩
  let ext (a : (i : U) → J × (J → Bool)) (k : Fin T) : J × (J → Bool) :=
    if hk : k ∈ U then a ⟨k,hk⟩ else (j0,fun _ => false)
  let endX : ((i : U) → J × (J → Bool)) → R → ℕ :=
    fun a => capacity_on_slices I (ext a) t
  have heval : Measurable eval := measurable_pi_apply _
  have hendX : Measurable endX := measurable_of_countable _
  have base := (run.indep_slices.indepFun_finset S U disjoint hslice).comp heval hendX
  have H (ω : Ω) : endX (fun i => slice i ω) = run.X ω t := by
    rw [← capacity_on_slices_eq I run ω t]
    apply capacity_on_slices_prefix
    intro k hk
    have hu : k ∈ U := by simpa [U] using hk
    simp [endX,ext,hu,slice]
  change IndepFun (fun ω => slice t ω) (fun ω => endX (fun i => slice i ω)) P at base
  simpa only [H] using base

theorem sale_ready_flag {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ}
    (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P) (t : Fin T) (j : J) :
    ∃ flag : (Fin T → J × (J → Bool)) → Bool,
      (∀ ω, flag (fun k => (run.req k ω,fun a => run.avail k a ω)) = true ↔ run.G t j ω) ∧
      IndepFun (fun ω => (run.req t ω,fun a => run.avail t a ω))
        (fun ω => flag (fun k => (run.req k ω,fun a => run.avail k a ω))) P := by
  let test : (R → ℕ) → Bool := fun x => if I.Servable x j then true else false
  let flag : (Fin T → J × (J → Bool)) → Bool := fun u => test (capacity_on_slices I u t)
  refine ⟨flag,?_,?_⟩
  · intro ω
    simp [flag,test,capacity_on_slices_eq I run ω t,PolicyRun.G]
  · have hm : Measurable test := measurable_of_countable _
    have H := (capacity_independent_current I run t j).comp measurable_id hm
    simpa [Function.comp_def,flag,capacity_on_slices_eq] using H

#print axioms capacity_independent_current
#print axioms sale_ready_flag
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace HighVarianceRM
variable {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T)
  {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)

private theorem finite_comp_integrable {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (g : Ω → A) (hg : Measurable g) (f : A → ℝ) :
    Integrable (fun ω => f (g ω)) P := by
  apply Integrable.of_bound ((measurable_of_countable f).comp hg).aestronglyMeasurable
    (∑ a : A, ‖f a‖)
  exact ae_of_all _ (fun ω => Finset.single_le_sum (f := fun a => ‖f a‖)
    (fun a _ => norm_nonneg _) (Finset.mem_univ (g ω)))

private def tr (ω : Ω) (k : Fin T) : J × (J → Bool) :=
  (run.req k ω,fun a => run.avail k a ω)

private theorem tr_meas : Measurable (tr I run) :=
  measurable_pi_lambda _ (fun k => (run.measurable_req k).prodMk
    (measurable_pi_lambda _ (run.measurable_avail k)))

private theorem cap_tr (ω : Ω) (n : ℕ) :
    capacity_on_slices I (tr I run ω) n = run.X ω n :=
  capacity_on_slices_eq I run ω n

private noncomputable def pot (n : ℕ) (u : Fin T → J × (J → Bool)) : ℝ :=
  I.Jt n (capacity_on_slices I u n)

private noncomputable def rew (t : Fin T) (u : Fin T → J × (J → Bool)) : ℝ :=
  if (u t).2 (u t).1 = true ∧ I.Servable (capacity_on_slices I u t) (u t).1
  then I.f (u t).1 else 0

private noncomputable def branch (t : Fin T) (x : R → ℕ) (j : J) : ℝ :=
  if I.Servable x j then
    max (I.f j + I.rho t * I.Jt (t+1) (I.consume x j))
      (I.rho t * I.Jt (t+1) x)
  else I.rho t * I.Jt (t+1) x

private theorem pointwise_step (t : Fin T) (ω : Ω) :
    rew I t (tr I run ω) + I.rho t * pot I (t+1) (tr I run ω) ≤
      branch I t (run.X ω t) (run.req t ω) := by
  have ht := t.isLt
  have hX : capacity_on_slices I (tr I run ω) t = run.X ω t :=
    capacity_on_slices_eq I run ω t
  have hX' : capacity_on_slices I (tr I run ω) (t+1) = run.X ω (t+1) :=
    capacity_on_slices_eq I run ω (t+1)
  simp only [rew, pot, hX, hX', tr, branch, PolicyRun.X, dif_pos ht, Fin.eta]
  by_cases hs : I.Servable (run.X ω t) (run.req t ω)
  · by_cases ha : run.avail t (run.req t ω) ω = true
    · simp [hs, ha, le_max_left]
    · simp [hs, ha, le_max_right]
  · simp [hs]

private theorem integral_branch (t : Fin T) :
    (∫ ω, branch I t (run.X ω t) (run.req t ω) ∂P) =
    ∫ ω, pot I t (tr I run ω) ∂P := by
  let indicator (j : J) (a : J) : ℝ := if a = j then 1 else 0
  let b (j : J) (x : R → ℕ) := branch I t x j
  have hi (j : J) : Measurable (indicator j) := measurable_of_countable _
  have hb (j : J) : Measurable (b j) := measurable_of_countable _
  have hx : Measurable (fun ω => run.X ω t) := by
    have H := (measurable_of_countable (capacity_on_slices I · t)).comp (tr_meas I run)
    simpa only [Function.comp_def, cap_tr] using H
  have hj (j : J) :
      IndepFun (fun ω => indicator j (run.req t ω)) (fun ω => b j (run.X ω t)) P := by
    have H := (capacity_independent_current I run t j).comp
      ((hi j).comp measurable_fst) (hb j)
    exact H
  have hmean (j : J) : (∫ ω, indicator j (run.req t ω) ∂P) = I.lam t j := by
    rw [← run.law_req t j]
    have hm : MeasurableSet {ω | run.req t ω = j} :=
      run.measurable_req t (measurableSet_singleton j)
    rw [show (fun ω => indicator j (run.req t ω)) =
      ({ω | run.req t ω = j} : Set Ω).indicator (fun _ => (1 : ℝ)) from by
        funext ω; by_cases h : run.req t ω = j <;> simp [indicator, Set.indicator, h]]
    rw [integral_indicator_const _ hm]
    simp
  have hs (ω : Ω) : branch I t (run.X ω t) (run.req t ω) =
      ∑ j, indicator j (run.req t ω) * b j (run.X ω t) := by
    rw [Finset.sum_eq_single (run.req t ω)]
    · simp [indicator, b]
    · intro j _ hj
      simp [indicator, Ne.symm hj]
    · simp
  have hpot (ω : Ω) : pot I t (tr I run ω) =
      ∑ j, I.lam t j * b j (run.X ω t) := by
    simp only [pot, cap_tr]
    rw [Instance.Jt]
    simp only [dif_pos t.isLt, Fin.eta]
    rfl
  have hbi (j : J) : Integrable (fun ω => b j (run.X ω t)) P := by
    have H := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
      (fun u => b j (capacity_on_slices I u t))
    simpa only [cap_tr, tr] using H
  have hprod (j : J) : Integrable (fun ω => indicator j (run.req t ω) * b j (run.X ω t)) P := by
    have H := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
      (fun u => indicator j (u t).1 * b j (capacity_on_slices I u t))
    simpa only [cap_tr, tr] using H
  simp only [hs, hpot]
  rw [integral_finsetSum _ (fun j _ => hprod j),
    integral_finsetSum _ (fun j _ => (hbi j).const_mul (I.lam t j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hj j).integral_fun_mul_eq_mul_integral
      ((hi j).comp (run.measurable_req t)).aestronglyMeasurable
      ((hb j).comp hx).aestronglyMeasurable, hmean, integral_const_mul]

theorem expected_bellman_step (t : Fin T) :
    (∫ ω, rew I t (tr I run ω) ∂P) +
      I.rho t * (∫ ω, pot I (t+1) (tr I run ω) ∂P) ≤
      ∫ ω, pot I t (tr I run ω) ∂P := by
  have hr := finite_comp_integrable (P := P) (tr I run) (tr_meas I run) (rew I t)
  have hp := finite_comp_integrable (P := P) (tr I run) (tr_meas I run) (pot I (t+1))
  have hb := finite_comp_integrable (P := P) (tr I run) (tr_meas I run)
    (fun u => branch I t (capacity_on_slices I u t) (u t).1)
  simp only [cap_tr, tr] at hb
  rw [← integral_branch I run t, ← integral_const_mul, ← integral_add hr (hp.const_mul _)]
  exact integral_mono (hr.add (hp.const_mul _)) hb (pointwise_step I run t)

#print axioms expected_bellman_step
end HighVarianceRM
namespace HighVarianceRM
variable {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T)
  {θ : ℝ} {y : Fin T → J → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I θ y P)

private noncomputable def live (t d : Fin T) : ℝ := if t ≤ d then 1 else 0

private theorem expected_live (t : Fin T) :
    (∫ ω, live t (run.D ω) ∂P) = I.surv t := by
  rw [← policy_survival_probability I run t]
  have hm : MeasurableSet {ω | t ≤ run.D ω} :=
    run.measurable_D measurableSet_Ici
  rw [show (fun ω => live t (run.D ω)) =
    ({ω | t ≤ run.D ω} : Set Ω).indicator (fun _ => (1 : ℝ)) from by
      funext ω; by_cases h : t ≤ run.D ω <;> simp [live, Set.indicator, h]]
  rw [integral_indicator_const _ hm]
  simp

private theorem revenue_expectation (t : Fin T) :
    (∫ ω, live t (run.D ω) * rew I t (tr I run ω) ∂P) =
      I.surv t * (∫ ω, rew I t (tr I run ω) ∂P) := by
  have hl : Measurable (live t) := measurable_of_countable _
  have hr : Measurable (rew I t) := measurable_of_countable _
  have H := run.indep_D.comp hl hr
  have h : IndepFun (fun ω => live t (run.D ω)) (fun ω => rew I t (tr I run ω)) P := H
  rw [h.integral_fun_mul_eq_mul_integral (hl.comp run.measurable_D).aestronglyMeasurable
    (hr.comp (tr_meas I run)).aestronglyMeasurable, expected_live I run t]

private theorem revenue_integral :
    run.JApp = ∑ t : Fin T, I.surv t * (∫ ω, rew I t (tr I run ω) ∂P) := by
  have hp (ω : Ω) : run.revenue ω =
      ∑ t : Fin T, live t (run.D ω) * rew I t (tr I run ω) := by
    unfold PolicyRun.revenue
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single (run.req t ω)]
    · simp only [rew, live, cap_tr, tr, PolicyRun.G, true_and, and_true]
      by_cases hd : t ≤ run.D ω <;>
        by_cases ha : run.avail t (run.req t ω) ω = true <;>
        by_cases hs : I.Servable (run.X ω t) (run.req t ω) <;>
        simp [hd, ha, hs]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hi (t : Fin T) : Integrable (fun ω => live t (run.D ω) * rew I t (tr I run ω)) P :=
    finite_comp_integrable (P := P) (fun ω => (run.D ω,tr I run ω))
      (run.measurable_D.prodMk (tr_meas I run)) (fun u => live t u.1 * rew I t u.2)
  unfold PolicyRun.JApp
  simp only [hp]
  rw [integral_finsetSum _ (fun t _ => hi t)]
  exact Finset.sum_congr rfl (fun t _ => revenue_expectation I run t)

end HighVarianceRM

namespace HighVarianceRM

/-- **The dynamic program dominates the approximate policy:** `J₁(c) ≥ J_App(c)`. Bai et al.,
*Fluid Approximations for Revenue Management under High-Variance Demand*, Management Science,
doi:10.1287/mnsc.2023.4769, §5, p. 12, and proof of Theorem 5.1, last sentence, p. 23.

**Formalization Note** `J1` is the value of the dynamic program, not a supremum over policies, so
this is a theorem relating a backward recursion to an expectation over a sample path. It holds for
every `θ` and `y`: a run only asks that its probabilities be probabilities. -/
theorem approx_le_optimal {R J : Type*} [Fintype R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) {θ : ℝ} {y : Fin T → J → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I θ y P) :
    run.JApp ≤ I.J1 := by
  let reward (n : ℕ) : ℝ :=
    if h : n < T then ∫ ω, rew I ⟨n,h⟩ (tr I run ω) ∂P else 0
  let potential (n : ℕ) : ℝ := ∫ ω, pot I n (tr I run ω) ∂P
  have start : potential 0 = I.J1 := by
    simp [potential, pot, capacity_on_slices, Instance.J1]
  have finish : potential T = 0 := by
    have h (x : R → ℕ) : I.Jt T x = 0 := by rw [Instance.Jt]; simp
    simp [potential, pot, h]
  have step (n : ℕ) (hn : n < T) :
      reward n + I.rho n * potential (n+1) ≤ potential n := by
    simpa [reward, potential, hn] using expected_bellman_step I run ⟨n,hn⟩
  have H := bellman_horizon_reduction I reward potential start finish step
  rw [revenue_integral I run]
  calc
    (∑ t : Fin T, I.surv t * (∫ ω, rew I t (tr I run ω) ∂P)) =
        ∑ t : Fin T, I.surv (t : ℕ) * reward t := by
      apply Finset.sum_congr rfl
      intro t _
      simp [reward, t.isLt]
    _ = ∑ n ∈ Finset.range T, I.surv n * reward n :=
      Fin.sum_univ_eq_sum_range (fun n : ℕ => I.surv n * reward n) T
    _ ≤ I.J1 := H

#print axioms approx_le_optimal
end HighVarianceRM

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace HighVarianceRM
universe uProbMain

theorem theorem_5_1_from_dp {R J : Type*} [Fintype R] [Nonempty R]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {T : ℕ} (I : Instance R J T) (hc : ∀ i, 1 ≤ I.c i)
    (hDP : ∀ {y : Fin T → J → ℝ} {Ω : Type uProbMain} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] (run : PolicyRun I I.theta y P), run.JApp ≤ I.J1) :
    (∃ y, I.IsOptimal y) ∧
      ∀ y, I.IsOptimal y →
        ∀ {Ω : Type uProbMain} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (run : PolicyRun I I.theta y P),
          run.JApp ≤ I.J1 ∧
            (1 - Real.sqrt (2 * Real.log I.cmin / I.cmin) - I.L / I.cmin) * I.objective y ≤
              run.JApp := by
  apply theorem_5_1_from_verified_bounds I hc hDP
  · intro y hy Ω _ P _ run t j
    obtain ⟨f,hf,hi⟩ := sale_ready_flag I run t j
    exact policy_sale_event_properties I hy run t j f hf hi
  · intro y hy Ω _ P _ run t j
    obtain ⟨ht0,ht1,_,_⟩ := policy_tuning I hc
    obtain ⟨A,B,C,D,E⟩ := availability_lower_bound_proof I ht0 ht1 hy run t j
    linarith only [A,B,C,D,E]

#print axioms theorem_5_1_from_dp
end HighVarianceRM

open MeasureTheory ProbabilityTheory HighVarianceRM
open scoped Classical

theorem solution {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {T : ℕ} (I : Instance R J T) (hc : ∀ i, 1 ≤ I.c i) :
    (∃ y, I.IsOptimal y) ∧
      ∀ y, I.IsOptimal y →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (run : PolicyRun I I.theta y P),
          run.JApp ≤ I.J1 ∧
            (1 - Real.sqrt (2 * Real.log I.cmin / I.cmin) - I.L / I.cmin) * I.objective y ≤
              run.JApp :=
  theorem_5_1_from_dp I hc (fun run => approx_le_optimal I run)

#print axioms solution
