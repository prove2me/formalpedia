-- Prove2me | solution 1 for WitnessExpansion.corollary_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:28:15.490479+00:00
-- url     : https://prove2.me/submissions/7bcb9757-9772-4f37-9c6a-1792ff1c616c

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

theorem diag_of_mem (d : ℕ) {U : unitaryGroup (Fin d) ℂ} (hU : U ∈ diagUnitaries d) :
    ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
  unfold diagUnitaries at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨θ, hθ⟩ := hx
    intro i j hij
    rw [hθ]; simp [diagU, Matrix.diagonal_apply_ne _ hij]
  | one => intro i j hij; simp [Matrix.one_apply_ne hij]
  | mul x y _ _ hx hy =>
    intro i j hij
    show (((x : Matrix (Fin d) (Fin d) ℂ)) * (y : Matrix (Fin d) (Fin d) ℂ)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; rw [hy _ _ hij]; simp
    · rw [hx _ _ (Ne.symm hk)]; simp
  | inv x _ hx =>
    intro i j hij
    rw [Matrix.UnitaryGroup.inv_val]
    simp [Matrix.star_apply, hx j i (Ne.symm hij)]

theorem diag_of_closure (d : ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : U ∈ (diagUnitaries d).topologicalClosure) :
    ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
  intro i j hij
  have hcl : IsClosed {V : unitaryGroup (Fin d) ℂ | (V : Matrix (Fin d) (Fin d) ℂ) i j = 0} := by
    refine isClosed_eq ?_ continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hsub : ((diagUnitaries d : Subgroup (unitaryGroup (Fin d) ℂ)) : Set _) ⊆
      {V : unitaryGroup (Fin d) ℂ | (V : Matrix (Fin d) (Fin d) ℂ) i j = 0} :=
    fun V hV => diag_of_mem d hV i j hij
  have := closure_minimal hsub hcl
  refine this ?_
  have h2 := hU
  rwa [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at h2

theorem unit_diag (d : ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) (j : Fin d) :
    star ((U : Matrix (Fin d) (Fin d) ℂ) j j) * (U : Matrix (Fin d) (Fin d) ℂ) j j = 1 := by
  have h := congrArg (fun M => M j j) (Matrix.mem_unitaryGroup_iff'.mp U.2)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro k _ hk; rw [hU k j hk]; simp
  · simp


def chiF {d : ℕ} (m : Fin d × Fin d → ℕ) (U : unitaryGroup (Fin d) ℂ) : ℂ :=
  ∏ p : Fin d × Fin d, ((U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2)) ^ (m p)

def Bal {d : ℕ} (m : Fin d × Fin d → ℕ) : Prop := ∀ j, ∑ k, m (j, k) = ∑ k, m (k, j)

theorem prod_aux {d : ℕ} (u : Fin d → ℂ) (hu : ∀ j, u j ≠ 0) (m : Fin d × Fin d → ℕ) :
    ∏ p : Fin d × Fin d, (u p.1 * (u p.2)⁻¹) ^ (m p) =
      ∏ j, u j ^ (((∑ k, m (j, k) : ℕ) : ℤ) - ((∑ k, m (k, j) : ℕ) : ℤ)) := by
  rw [Fintype.prod_prod_type]
  simp only [mul_pow]
  simp only [Finset.prod_mul_distrib]
  have h1 : ∏ j, ∏ k, u j ^ m (j, k) = ∏ j, u j ^ (∑ k, m (j, k)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have h2 : ∏ j, ∏ k, (u k)⁻¹ ^ m (j, k) = ∏ j, (u j)⁻¹ ^ (∑ k, m (k, j)) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (hu j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]

theorem chi_eq {d : ℕ} (m : Fin d × Fin d → ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    chiF m U = ∏ j, ((U : Matrix (Fin d) (Fin d) ℂ) j j) ^
      (((∑ k, m (j, k) : ℕ) : ℤ) - ((∑ k, m (k, j) : ℕ) : ℤ)) := by
  have h1 := unit_diag d hU
  have hne : ∀ j, (U : Matrix (Fin d) (Fin d) ℂ) j j ≠ 0 := fun j h => by
    have := h1 j; rw [h] at this; simp at this
  have hinv : ∀ j, star ((U : Matrix (Fin d) (Fin d) ℂ) j j) = ((U : Matrix (Fin d) (Fin d) ℂ) j j)⁻¹ :=
    fun j => eq_inv_of_mul_eq_one_left (h1 j)
  unfold chiF
  simp only [hinv]
  exact prod_aux _ hne m

theorem chi_balanced {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : Bal m) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) : chiF m U = 1 := by
  rw [chi_eq m hU]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [hm j]; simp

theorem chi_mul {d : ℕ} (m : Fin d × Fin d → ℕ) {h : unitaryGroup (Fin d) ℂ}
    (hh : ∀ i j, i ≠ j → (h : Matrix (Fin d) (Fin d) ℂ) i j = 0) (g : unitaryGroup (Fin d) ℂ) :
    chiF m (h * g) = chiF m h * chiF m g := by
  have hd : ∀ j, ((h * g : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j j =
      (h : Matrix (Fin d) (Fin d) ℂ) j j * (g : Matrix (Fin d) (Fin d) ℂ) j j := by
    intro j
    show ((h : Matrix (Fin d) (Fin d) ℂ) * (g : Matrix (Fin d) (Fin d) ℂ)) j j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk; rw [hh j k (Ne.symm hk)]; simp
    · simp
  unfold chiF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hd, hd, star_mul', ← mul_pow]
  ring

def diagUU (d : ℕ) (θ : Fin d → ℝ) : unitaryGroup (Fin d) ℂ :=
  ⟨diagU d θ, by
    rw [Matrix.mem_unitaryGroup_iff']
    unfold diagU
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext k
    simp [← Complex.exp_conj, ← Complex.exp_add]⟩

theorem diagUU_mem (d : ℕ) (θ : Fin d → ℝ) : diagUU d θ ∈ (diagUnitaries d).topologicalClosure :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨θ, rfl⟩)



def muG (d : ℕ) : Measure ((diagUnitaries d).topologicalClosure) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (diagUnitaries d).topologicalClosure)

instance muG_prob (d : ℕ) : IsProbabilityMeasure (muG d) :=
  ⟨by
    have := Measure.haarMeasure_self (G := (diagUnitaries d).topologicalClosure)
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (diagUnitaries d).topologicalClosure))
    simpa [muG] using this⟩

instance muG_inv (d : ℕ) : (muG d).IsMulLeftInvariant := by
  unfold muG; infer_instance

theorem haarProb_eq (d : ℕ) : haarProb (diagUnitaries d) = (muG d).map Subtype.val := rfl

theorem chiF_cont {d : ℕ} (m : Fin d × Fin d → ℕ) : Continuous (chiF m) := by
  unfold chiF
  refine continuous_finset_prod _ fun p _ => ?_
  refine Continuous.pow (Continuous.mul ?_ (continuous_star.comp ?_)) _
  · exact (continuous_apply p.1).comp ((continuous_apply p.1).comp continuous_subtype_val)
  · exact (continuous_apply p.2).comp ((continuous_apply p.2).comp continuous_subtype_val)

theorem integral_haarProb {d : ℕ} (f : unitaryGroup (Fin d) ℂ → ℂ) (hf : Continuous f) :
    ∫ U, f U ∂(haarProb (diagUnitaries d)) = ∫ g, f g.1 ∂(muG d) := by
  rw [haarProb_eq, integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]

theorem chi_int_bal {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : Bal m) :
    ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) = 1 := by
  rw [integral_haarProb _ (chiF_cont m)]
  have : ∀ g : (diagUnitaries d).topologicalClosure, chiF m g.1 = 1 :=
    fun g => chi_balanced hm (diag_of_closure d g.2)
  simp [this]

theorem chi_int_unbal {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : ¬ Bal m) :
    ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) = 0 := by
  rw [integral_haarProb _ (chiF_cont m)]
  unfold Bal at hm
  push_neg at hm
  obtain ⟨j0, hj0⟩ := hm
  set e : ℤ := ((∑ k, m (j0, k) : ℕ) : ℤ) - ((∑ k, m (k, j0) : ℕ) : ℤ) with he
  have hne : e ≠ 0 := by
    intro h; apply hj0; omega
  let θ : Fin d → ℝ := Pi.single j0 (Real.pi / (e : ℝ))
  let h : (diagUnitaries d).topologicalClosure := ⟨diagUU d θ, diagUU_mem d θ⟩
  have hdiag : ∀ i j, i ≠ j → ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
    intro i j hij
    show diagU d θ i j = 0
    simp [diagU, Matrix.diagonal_apply_ne _ hij]
  have hchi : chiF m (diagUU d θ) = -1 := by
    rw [chi_eq m hdiag]
    rw [Finset.prod_eq_single j0]
    · have : ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j0 j0 =
          Complex.exp (Complex.I * (((Real.pi / (e : ℝ) : ℝ)) : ℂ)) := by
        show diagU d θ j0 j0 = _
        simp [diagU, θ]
      rw [this, ← he, ← Complex.exp_int_mul]
      have : (e : ℂ) * (Complex.I * ((Real.pi / (e : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
        have : (e : ℂ) ≠ 0 := by exact_mod_cast hne
        push_cast
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    · intro j _ hj
      have : ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j j = 1 := by
        show diagU d θ j j = _
        simp [diagU, θ, Pi.single_apply, hj]
      rw [this]; simp
    · simp
  have key : ∫ g, chiF m g.1 ∂(muG d) = ∫ g, chiF m (h * g).1 ∂(muG d) :=
    (integral_mul_left_eq_self (fun g : (diagUnitaries d).topologicalClosure => chiF m g.1) h).symm
  have key2 : ∫ g, chiF m (h * g).1 ∂(muG d) = -∫ g, chiF m g.1 ∂(muG d) := by
    have : ∀ g : (diagUnitaries d).topologicalClosure, chiF m (h * g).1 = -1 * chiF m g.1 := by
      intro g
      have := chi_mul m hdiag g.1
      rw [← hchi]; exact this
    simp only [this]
    rw [integral_const_mul]; ring
  have : ∫ g, chiF m g.1 ∂(muG d) = -∫ g, chiF m g.1 ∂(muG d) := key.trans key2
  have h2 : (2 : ℂ) * ∫ g, chiF m g.1 ∂(muG d) = 0 := by linear_combination this
  simpa using h2


def cc (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) : ℂ :=
  if p.1 ≠ p.2 then ρ p.1 p.2 else 0

theorem xi_expand (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    xiFun d ρ U = ∑ p : Fin d × Fin d, cc d ρ p *
      ((U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2)) := by
  have hUd : (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun j => (U : Matrix (Fin d) (Fin d) ℂ) j j) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hU i j h]
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℂ, (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal u := ⟨_, hUd⟩
  have hd1 : ((d : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    intro h
    have h2 : (d : ℝ) = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have key : ∀ i j, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u) i j =
      star (u i) * xiOp d i j * u j := by
    intro i j
    rw [Matrix.mul_diagonal, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul]
    simp
  unfold xiFun
  rw [hu]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have h2 : ∀ i, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u * ρ) i i =
      ∑ j, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u) i j * ρ j i :=
    fun i => Matrix.mul_apply
  simp only [h2, key]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [xiOp, cc]
  · simp only [xiOp, cc, h, ne_eq, not_false_eq_true, if_true, Matrix.diagonal_apply_eq]
    have h' : j ≠ i := Ne.symm h
    simp only [h', not_false_eq_true, if_true]
    field_simp

def m1 {d : ℕ} (p : Fin d × Fin d) : Fin d × Fin d → ℕ := fun r => if r = p then 1 else 0

theorem chiF_add {d : ℕ} (m m' : Fin d × Fin d → ℕ) (U : unitaryGroup (Fin d) ℂ) :
    chiF (m + m') U = chiF m U * chiF m' U := by
  unfold chiF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Pi.add_apply, pow_add]

theorem chiF_m1 {d : ℕ} (p : Fin d × Fin d) (U : unitaryGroup (Fin d) ℂ) :
    chiF (m1 p) U = (U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2) := by
  unfold chiF m1
  simp [pow_ite]

theorem m1_row {d : ℕ} (p : Fin d × Fin d) (j : Fin d) :
    ∑ k, m1 p (j, k) = if p.1 = j then 1 else 0 := by
  unfold m1
  obtain ⟨a, b⟩ := p
  by_cases h : a = j
  · subst h; simp [Prod.ext_iff]
  · simp [Prod.ext_iff, h, Ne.symm h]

theorem m1_col {d : ℕ} (p : Fin d × Fin d) (j : Fin d) :
    ∑ k, m1 p (k, j) = if p.2 = j then 1 else 0 := by
  unfold m1
  obtain ⟨a, b⟩ := p
  by_cases h : b = j
  · subst h; simp [Prod.ext_iff]
  · simp [Prod.ext_iff, h, Ne.symm h]

theorem bal_m1 {d : ℕ} (p : Fin d × Fin d) : Bal (m1 p) ↔ p.1 = p.2 := by
  unfold Bal
  simp only [m1_row, m1_col]
  constructor
  · intro h
    have := h p.1
    by_contra hne
    simp at this
    exact hne this.symm
  · intro h j; rw [h]

theorem bal_m2 {d : ℕ} (p q : Fin d × Fin d) (hp : p.1 ≠ p.2) :
    Bal (m1 p + m1 q) ↔ q = (p.2, p.1) := by
  unfold Bal
  simp only [Pi.add_apply, Finset.sum_add_distrib, m1_row, m1_col]
  constructor
  · intro h
    have h1 := h p.1
    have h2 := h p.2
    obtain ⟨q1, q2⟩ := q
    simp only [hp, Ne.symm hp, if_true, if_false] at h1 h2
    simp only [Prod.ext_iff]
    by_cases a1 : q1 = p.1 <;> by_cases a2 : q2 = p.1 <;> by_cases a3 : q1 = p.2 <;>
      by_cases a4 : q2 = p.2 <;> simp_all
  · intro h j
    subst h
    simp only
    omega

theorem int_chi_m1 {d : ℕ} (p : Fin d × Fin d) :
    ∫ U, chiF (m1 p) U ∂(haarProb (diagUnitaries d)) = if p.1 = p.2 then 1 else 0 := by
  by_cases h : p.1 = p.2
  · rw [if_pos h]; exact chi_int_bal ((bal_m1 p).2 h)
  · rw [if_neg h]; exact chi_int_unbal (fun hb => h ((bal_m1 p).1 hb))

theorem int_chi_m2 {d : ℕ} (p q : Fin d × Fin d) (hp : p.1 ≠ p.2) :
    ∫ U, chiF (m1 p + m1 q) U ∂(haarProb (diagUnitaries d)) = if q = (p.2, p.1) then 1 else 0 := by
  by_cases h : q = (p.2, p.1)
  · rw [if_pos h]; exact chi_int_bal ((bal_m2 p q hp).2 h)
  · rw [if_neg h]; exact chi_int_unbal (fun hb => h ((bal_m2 p q hp).1 hb))

theorem xiFun_cont (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Continuous (xiFun d ρ) := by
  unfold xiFun
  have hv : Continuous (fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_subtype_val
  fun_prop

theorem int_expand {d : ℕ} {ι : Type} [Fintype ι] (f : unitaryGroup (Fin d) ℂ → ℂ) (hf : Continuous f)
    (coef : ι → ℂ) (m : ι → Fin d × Fin d → ℕ)
    (h : ∀ g ∈ (diagUnitaries d).topologicalClosure, f g = ∑ i, coef i * chiF (m i) g) :
    ∫ U, f U ∂(haarProb (diagUnitaries d)) =
      ∑ i, coef i * ∫ U, chiF (m i) U ∂(haarProb (diagUnitaries d)) := by
  rw [integral_haarProb f hf]
  have h1 : (fun g : (diagUnitaries d).topologicalClosure => f g.1) =
      fun g => ∑ i, coef i * chiF (m i) g.1 := funext fun g => h g.1 g.2
  rw [h1]
  have hint : ∀ i, MeasureTheory.Integrable
      (fun g : (diagUnitaries d).topologicalClosure => coef i * chiF (m i) g.1) (muG d) := by
    intro i
    have hc : Continuous (fun g : (diagUnitaries d).topologicalClosure => coef i * chiF (m i) g.1) :=
      continuous_const.mul ((chiF_cont (m i)).comp continuous_subtype_val)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← integral_haarProb _ (chiF_cont (m i))]

theorem int_xi (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U, xiFun d ρ U ∂(haarProb (diagUnitaries d)) = 0 := by
  rw [int_expand (xiFun d ρ) (xiFun_cont d ρ) (cc d ρ) m1 (fun g hg => by
    rw [xi_expand d hd ρ (diag_of_closure d hg)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chiF_m1])]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [int_chi_m1]
  by_cases h : p.1 = p.2
  · simp [cc, h]
  · simp [h]

theorem int_xi2 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U, (xiFun d ρ U) ^ 2 ∂(haarProb (diagUnitaries d)) =
      ∑ p : Fin d × Fin d, cc d ρ p * cc d ρ (p.2, p.1) := by
  rw [int_expand (fun U => (xiFun d ρ U) ^ 2) ((xiFun_cont d ρ).pow 2)
    (fun x : (Fin d × Fin d) × (Fin d × Fin d) => cc d ρ x.1 * cc d ρ x.2)
    (fun x => m1 x.1 + m1 x.2) (fun g hg => by
    rw [xi_expand d hd ρ (diag_of_closure d hg), sq, Finset.sum_mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [chiF_add, chiF_m1, chiF_m1]
    ring)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = p.2
  · simp [cc, hp]
  · simp only
    rw [Finset.sum_eq_single (p.2, p.1)]
    · rw [int_chi_m2 p _ hp]; simp
    · intro q _ hq
      rw [int_chi_m2 p q hp, if_neg hq]; simp
    · simp

theorem conj1 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) :
    ∫ U, (xiFun d ρ U) ^ 2 ∂(haarProb (diagUnitaries d)) =
      ((∑ j, ∑ k, if j ≠ k then ‖ρ j k‖ ^ 2 else 0 : ℝ) : ℂ) := by
  rw [int_xi2 d hd ρ, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · simp [cc, h]
  · have h' : k ≠ j := Ne.symm h
    have hh : ρ k j = star (ρ j k) := (hρ.apply k j).symm
    simp only [cc, h, h', ne_eq, not_false_eq_true, if_true, hh]
    rw [Complex.star_def, Complex.mul_conj']
    push_cast; rfl

theorem integrable_hp {d : ℕ} (f : unitaryGroup (Fin d) ℂ → ℂ) (hf : Continuous f) :
    MeasureTheory.Integrable f (haarProb (diagUnitaries d)) := by
  rw [haarProb_eq]
  refine (MeasureTheory.integrable_map_measure hf.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).2 ?_
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance hp_prob (d : ℕ) : MeasureTheory.IsProbabilityMeasure (haarProb (diagUnitaries d)) := by
  rw [haarProb_eq]
  exact ⟨by rw [MeasureTheory.Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩

theorem int_congr_closure {d : ℕ} (f1 f2 : unitaryGroup (Fin d) ℂ → ℂ) (h1 : Continuous f1)
    (h2 : Continuous f2) (h : ∀ g ∈ (diagUnitaries d).topologicalClosure, f1 g = f2 g) :
    ∫ U, f1 U ∂(haarProb (diagUnitaries d)) = ∫ U, f2 U ∂(haarProb (diagUnitaries d)) := by
  rw [integral_haarProb f1 h1, integral_haarProb f2 h2]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => h g.1 g.2)

theorem xi_conj (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    {U : unitaryGroup (Fin d) ℂ} (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    star (xiFun d ρ U) = xiFun d ρ U := by
  rw [xi_expand d hd ρ hU]
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  obtain ⟨a, b⟩ := p
  simp only [star_mul', Equiv.prodComm_apply, Prod.swap_prod_mk, star_star]
  have : star (cc d ρ (a, b)) = cc d ρ (b, a) := by
    by_cases h : a = b
    · simp [cc, h]
    · have h' : b ≠ a := Ne.symm h
      simp only [cc, h, h', ne_eq, not_false_eq_true, if_true]
      exact hρ.apply b a
  rw [this]
  ring

theorem trace_std (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : ρ.trace = 1)
    (U : unitaryGroup (Fin d) ℂ) :
    (star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace =
      1 - xiFun d ρ U / ((d : ℂ) - 1) := by
  have hd1 : ((d : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    intro h
    have h2 : (d : ℝ) = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hu : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  unfold xiStd xiFun
  rw [mul_div_cancel_left₀ _ hd1]
  have : star (U : Matrix (Fin d) (Fin d) ℂ) * (1 - xiOp d) * (U : Matrix (Fin d) (Fin d) ℂ) * ρ =
      ρ - star (U : Matrix (Fin d) (Fin d) ℂ) * xiOp d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ := by
    have e : star (U : Matrix (Fin d) (Fin d) ℂ) * (1 - xiOp d) * (U : Matrix (Fin d) (Fin d) ℂ) =
        1 - star (U : Matrix (Fin d) (Fin d) ℂ) * xiOp d * (U : Matrix (Fin d) (Fin d) ℂ) := by
      rw [mul_sub, sub_mul, mul_one, hu]
    rw [e, sub_mul, one_mul]
  rw [this, Matrix.trace_sub, htr]

theorem wexp_cast (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ)
    {U : unitaryGroup (Fin d) ℂ} (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    ((wexp (xiStd d) U ρ : ℝ) : ℂ) = 1 - xiFun d ρ U * ((d : ℂ) - 1)⁻¹ := by
  have hT := trace_std d hd ρ hρ.2 U
  have hx := xi_conj d hd ρ hρ.1.isHermitian hU
  have hre : (((star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace.re : ℝ) : ℂ) =
      (star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace := by
    rw [Complex.conj_eq_iff_re.symm, hT]
    simp only [Complex.star_def] at hx
    simp [map_sub, map_div₀, hx, div_eq_mul_inv]
  unfold wexp
  rw [hre, hT, div_eq_mul_inv]

theorem wexp_cont (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun U : unitaryGroup (Fin d) ℂ => wexp (xiStd d) U ρ) := by
  unfold wexp
  have hv : Continuous (fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_subtype_val
  fun_prop

theorem moment2 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ) :
    weMoment (xiStd d) (diagUnitaries d) 2 ρ =
      1 + ((d : ℝ) - 1)⁻¹ ^ 2 * ∑ j, ∑ k, (if j ≠ k then ‖ρ j k‖ ^ 2 else 0) := by
  apply Complex.ofReal_injective
  unfold weMoment
  have h1 : ((∫ U, (wexp (xiStd d) U ρ) ^ 2 ∂(haarProb (diagUnitaries d)) : ℝ) : ℂ) =
      ∫ U, (((wexp (xiStd d) U ρ) ^ 2 : ℝ) : ℂ) ∂(haarProb (diagUnitaries d)) :=
    (integral_ofReal).symm
  rw [h1]
  have hc : Continuous (fun U : unitaryGroup (Fin d) ℂ => (((wexp (xiStd d) U ρ) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((wexp_cont d ρ).pow 2)
  set c : ℂ := ((d : ℂ) - 1)⁻¹ with hcdef
  have hxc := xiFun_cont d ρ
  have hcont2 : Continuous (fun U : unitaryGroup (Fin d) ℂ =>
      1 - (2 * c) * xiFun d ρ U + c ^ 2 * (xiFun d ρ U) ^ 2) := by fun_prop
  rw [int_congr_closure _ (fun U => 1 - (2 * c) * xiFun d ρ U + c ^ 2 * (xiFun d ρ U) ^ 2) hc hcont2
    (fun g hg => by
      have := wexp_cast d hd ρ hρ (diag_of_closure d hg)
      push_cast
      rw [this]; ring)]
  have i1 := integrable_hp (d := d) (fun U => xiFun d ρ U) hxc
  have i2 := integrable_hp (d := d) (fun U => (xiFun d ρ U) ^ 2) (hxc.pow 2)
  rw [MeasureTheory.integral_add, MeasureTheory.integral_sub, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, int_xi d hd ρ, conj1 d hd ρ hρ.1.isHermitian]
  · simp [c]
  · exact MeasureTheory.integrable_const _
  · exact i1.const_mul _
  · exact (MeasureTheory.integrable_const _).sub (i1.const_mul _)
  · exact i2.const_mul _

theorem thresh (d : ℕ) (hd : 2 ≤ d) :
    weThreshold (xiStd d) (diagUnitaries d) 2 (incoherent d) = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := by
    have : (d : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have n1 : ∀ σ ∈ incoherent d, weNorm (xiStd d) (diagUnitaries d) 2 σ = 1 := by
    intro σ hσ
    unfold weNorm
    rw [moment2 d hd σ hσ.1]
    have : ∑ j : Fin d, ∑ k : Fin d, (if j ≠ k then ‖σ j k‖ ^ 2 else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h : j = k
      · simp [h]
      · simp [h, hσ.2 j k h]
    rw [this]; simp
  have h0 : ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ incoherent d := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine Matrix.PosSemidef.one.smul ?_
      have : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := by positivity
      have e : ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [e]; exact Complex.zero_le_real.mpr this
    · simp [Matrix.trace_smul]
      field_simp
    · intro j k h
      simp [Matrix.one_apply_ne h]
  have himg : (fun σ => weNorm (xiStd d) (diagUnitaries d) 2 σ) '' incoherent d = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact n1 σ hσ
    · intro hx; subst hx; exact ⟨_, h0, n1 _ h0⟩
  unfold weThreshold
  rw [himg, csSup_singleton]

theorem main (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ) :
    ∫ U, (xiFun d ρ U) ^ 2 ∂(haarProb (diagUnitaries d)) =
      ((∑ j, ∑ k, if j ≠ k then ‖ρ j k‖ ^ 2 else 0 : ℝ) : ℂ) ∧
    weMoment (xiStd d) (diagUnitaries d) 2 ρ =
      1 + ((d : ℝ) - 1)⁻¹ ^ 2 * ∑ j, ∑ k, (if j ≠ k then ‖ρ j k‖ ^ 2 else 0) ∧
    weThreshold (xiStd d) (diagUnitaries d) 2 (incoherent d) = 1 :=
  ⟨conj1 d hd ρ hρ.1.isHermitian, moment2 d hd ρ hρ, thresh d hd⟩

end WitnessExpansion

set_option autoImplicit false

theorem solution (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WitnessExpansion.IsState ρ) :
    ∫ U, (WitnessExpansion.xiFun d ρ U) ^ 2 ∂(WitnessExpansion.haarProb (WitnessExpansion.diagUnitaries d)) =
      ((∑ j, ∑ k, if j ≠ k then ‖ρ j k‖ ^ 2 else 0 : ℝ) : ℂ) ∧
    WitnessExpansion.weMoment (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) 2 ρ =
      1 + ((d : ℝ) - 1)⁻¹ ^ 2 * ∑ j, ∑ k, (if j ≠ k then ‖ρ j k‖ ^ 2 else 0) ∧
    WitnessExpansion.weThreshold (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) 2 (WitnessExpansion.incoherent d) = 1 :=
  WitnessExpansion.main d hd ρ hρ
