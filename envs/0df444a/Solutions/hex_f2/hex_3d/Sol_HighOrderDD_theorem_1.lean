-- Prove2me | solution 1 for HighOrderDD.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-12T15:19:30.503709+00:00
-- url     : https://prove2.me/submissions/00252fcf-9bb7-41e4-a074-ea83cf6620d8

import Mathlib
import Definitions.hex_90.hex_38.Def_HighOrderDD_SystemBath
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Theorems.hex_12.hex_58.Thm_BorsukUlam_exists_eq_neg
set_option autoImplicit false

section
open MeasureTheory Polynomial Filter Topology
namespace Necklace
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
-- Restricted to the unit sphere this is the usual Borsuk–Ulam conclusion.
def Antipodes (n : ℕ) : Prop :=
  ∀ F : Vec n → Fin n → ℝ, (∀ x ≠ 0, ContinuousAt F x) →
    ∃ x ≠ 0, F x = F (-x)

def pos (x : Vec n) := {t : ℝ | 0 < (ofFn _ x).eval t}
lemma meas (x : Vec n) : MeasurableSet (pos x) :=
  measurableSet_lt measurable_const (ofFn _ x).continuous.measurable

lemma roots_ae {x : Vec n} (hx : x ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, (ofFn _ x).eval t ≠ 0 := by
  have hp : ofFn _ x ≠ 0 := fun h => hx (injective_ofFn _ (h.trans (map_zero _).symm))
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ∉ (ofFn _ x).roots.toFinset from
    ae_iff.mpr (by simp only [not_not]; exact (ofFn _ x).roots.toFinset.finite_toSet.measure_zero volume)]
    with t ht
  exact fun h => ht (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))

abbrev μ := volume.restrict (Set.Ioc (0:ℝ) 1)

lemma cont {f : ℝ → ℝ} (hf : Integrable f μ) {x : Vec n} (hx : x ≠ 0) :
    ContinuousAt (fun y : Vec n => ∫ t, (pos y).indicator f t ∂μ) x := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact Eventually.of_forall fun y => (hf.indicator (meas y)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t => by
      by_cases h : t ∈ pos y <;> simp [h]
  · exact hf.norm
  · filter_upwards [ae_restrict_of_ae (s := Set.Ioc (0:ℝ) 1) (roots_ae hx)] with t ht
    have hc : Continuous (fun y : Vec n => (ofFn _ y).eval t) := by
      simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
      fun_prop
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne ht with h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp [pos, not_lt.mpr h.le, not_lt.mpr (le_of_lt hy)]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [pos, h, show 0 < (ofFn _ y).eval t from hy]

def Splits (f : Fin n → ℝ → ℝ) (A : Set ℝ) :=
  ∀ j, (∫ t, A.indicator (f j) t ∂μ) = ∫ t, Aᶜ.indicator (f j) t ∂μ

theorem bisect (bu : Antipodes n) (f : Fin n → ℝ → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∃ x : Vec n, x ≠ 0 ∧ Splits f (pos x) := by
  obtain ⟨x,hx,h⟩ := bu (fun y j => ∫ t, (pos y).indicator (f j) t ∂μ)
    (fun _ he => continuousAt_pi.mpr fun j => cont (hf j) he)
  refine ⟨x,hx,fun j => (congrFun h j).trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_of_ae (s := Set.Ioc (0:ℝ) 1) (roots_ae hx)] with t ht
  simp only [Set.indicator, pos, Set.mem_compl_iff, Set.mem_ofPred_eq, map_neg, eval_neg]
  split_ifs <;> first | rfl | exfalso; apply ht; linarith

def cuts (x : Vec n) := (ofFn _ x).roots.toFinset.filter (fun t => t ∈ Set.Ioo (0:ℝ) 1)
lemma count (x : Vec n) : (cuts x).card ≤ n := by
  exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) x))))

def Stable (A : Set ℝ) (C : Finset ℝ) :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → (∀ t ∈ Set.Icc u v, t ∉ C) → (u ∈ A ↔ v ∈ A)

lemma stable {x : Vec n} (hx : x ≠ 0) : Stable (pos x) (cuts x) := by
  intro u v hu huv hv h
  have hp : ofFn _ x ≠ 0 := fun e => hx (injective_ofFn _ (e.trans (map_zero _).symm))
  have no : (0:ℝ) ∉ (fun t => (ofFn _ x).eval t) '' Set.Icc u v := by
    rintro ⟨t,ht,he⟩
    exact h t ht (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),
      hu.trans_le ht.1, ht.2.trans_lt hv⟩)
  exact ⟨by intro a; by_contra b'; exact (no (intermediate_value_Icc' huv
    (ofFn _ x).continuous.continuousOn ⟨le_of_not_gt b', le_of_lt a⟩)),
    by intro b; by_contra a'; exact (no (intermediate_value_Icc huv
    (ofFn _ x).continuous.continuousOn ⟨le_of_not_gt a', le_of_lt b⟩))⟩
end
end Necklace
end

section
open MeasureTheory
namespace Necklace
lemma halves {f : ℝ → ℝ} (hf : Integrable f μ) {B : Set ℝ} (hb : MeasurableSet B)
    (he : (∫ t, B.indicator f t ∂μ) = ∫ t, Bᶜ.indicator f t ∂μ) :
    (∫ t, f t ∂μ) = 2 * ∫ t, B.indicator f t ∂μ := by
  rw [two_mul]
  calc
    _ = (∫ t, B.indicator f t ∂μ) + ∫ t, Bᶜ.indicator f t ∂μ := by
      rw [← integral_add (hf.indicator hb) (hf.indicator hb.compl)]
      congr 1
      funext t
      by_cases ht : t ∈ B <;> simp [ht]
    _ = _ := by rw [he]

end Necklace
end

section
open Metric
namespace Necklace
noncomputable section

-- Standard Borsuk–Ulam in ambient coordinates, without choosing an extension off the sphere.
def SphereBU (n : ℕ) : Prop :=
  ∀ F : EuclideanSpace ℝ (Fin (n+1)) → Fin n → ℝ,
    ContinuousOn F (sphere 0 1) → ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      F x = F (-x)

theorem fromSphere {n : ℕ} (h : SphereBU n) : Antipodes n := by
  intro F hc
  let v : EuclideanSpace ℝ (Fin (n+1)) → Vec n := fun x i => x i
  have hv : Continuous v := by unfold v; fun_prop
  have hn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1, v x ≠ 0 := by
    intro x hx he
    have hz : x = 0 := by ext i; exact congrFun he i
    simp [hz] at hx
  obtain ⟨x,hx,e⟩ := h (F ∘ v) (fun x hx =>
    ((hc _ (hn x hx)).comp hv.continuousAt).continuousWithinAt)
  exact ⟨v x,hn x hx,e⟩

end
end Necklace
end

section

namespace Necklace

abbrev UnitSphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 : ℝ))

/-- The input matches SphereOddDegree.borsuk_ulam in akopjan/HamSandwich. -/
def HamSandwichBU (n : ℕ) : Prop :=
  ∀ f : C(UnitSphere (n + 1), EuclideanSpace ℝ (Fin (n + 1))),
    ∃ x, f x = f (-x)

theorem sphere_of_ham {n : ℕ} (h : HamSandwichBU n) : SphereBU (n+1) := by
  intro F hF
  let f : C(UnitSphere (n+1), EuclideanSpace ℝ (Fin (n+1))) :=
    ⟨fun x => WithLp.toLp 2 (F x.val), by
      have hc : Continuous (fun x : UnitSphere (n+1) => F x.val) :=
        continuousOn_iff_continuous_domRestrict.mp hF
      exact (PiLp.continuous_toLp 2 _).comp hc⟩
  obtain ⟨x,e⟩ := h f
  exact ⟨x.val,x.property,congrArg (fun z => WithLp.ofLp z) e⟩

end Necklace
end

section
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD
namespace DDT
noncomputable section
variable {n : ℕ}
abbrev W (n : ℕ) := PauliWord (Fin n)
abbrev A (n : ℕ) := Op (Fin n)
lemma tmul (M N : Fin n → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun i => M i * N i) := by
  ext a b
  simp only [tensorOp, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i j => M i (a i) j * N i j (b i))).symm

lemma sq (s : W n) : pauliOp s * pauliOp s = 1 := by
  have h (i : Fin 4) : pauli1 i * pauli1 i = 1 := by
    fin_cases i <;> ext a b <;> cases a <;> cases b <;>
      norm_num [pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, mul_apply, Fintype.sum_bool, one_apply, diagonal_apply, Complex.I_mul_I]
  unfold pauliOp
  rw [tmul]
  simp_rw [h]
  ext a b
  simp [tensorOp, one_apply, Fintype.prod_ite_zero, funext_iff]

lemma orth (s t : W n) (hne : t ≠ s) : trace (pauliOp s * pauliOp t) = 0 := by
  have h (a b : Fin 4) (hab : b ≠ a) : trace (pauli1 a * pauli1 b) = 0 := by
    fin_cases a <;> fin_cases b <;>
      norm_num [trace, diag_apply, pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, mul_apply, Fintype.sum_bool, one_apply, diagonal_apply, Complex.I_mul_I] at *
  unfold pauliOp
  rw [tmul]
  change (∑ x : Fin n → Bool, ∏ i, (pauli1 (s i) * pauli1 (t i)) (x i) (x i)) = 0
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i j => (pauli1 (s i) * pauli1 (t i)) j j)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi)

lemma fourth (g : A n) (hg : g ∈ pauliGroup (Fin n)) : g ^ 4 = 1 := by
  obtain ⟨j,s,rfl⟩ := hg
  rw [smul_pow, pow_right_comm, Complex.I_pow_four, one_pow, one_smul,
    show 4 = 2 * 2 by decide, pow_mul, pow_two (pauliOp s), sq, one_pow]

def z (a b : Fin 4) : ℝ := if a = 0 ∨ b = 0 ∨ a = b then (1 : ℝ) else -1
lemma small (a b : Fin 4) : (pauli1 a)ᴴ * pauli1 b * pauli1 a = z a b • pauli1 b := by
    fin_cases a <;> fin_cases b <;> ext i k <;> cases i <;> cases k <;>
      norm_num [z, pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Matrix.diagonal_apply, Complex.I_mul_I]

lemma pm (g : A n) (hg : g ∈ pauliGroup (Fin n)) (s : W n) :
    gᴴ * pauliOp s * g = pauliOp s ∨ gᴴ * pauliOp s * g = -pauliOp s := by
  obtain ⟨j,t,rfl⟩ := hg
  have phase : star (Complex.I ^ (j : ℕ)) * Complex.I ^ (j : ℕ) = 1 := by
    rw [star_pow, ← mul_pow]
    simp [Complex.I_mul_I]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase, one_smul]
  have adj : (pauliOp t)ᴴ = tensorOp (fun i => (pauli1 (t i))ᴴ) := by
    ext a b
    simp [pauliOp, tensorOp]
  have zz : (∏ i, z (t i) (s i)) = 1 ∨ (∏ i, z (t i) (s i)) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by unfold z; split <;> norm_num
  rw [adj]
  unfold pauliOp
  rw [tmul, tmul]
  simp_rw [small]
  have e : tensorOp (fun i => z (t i) (s i) • pauli1 (s i)) =
      (∏ i, z (t i) (s i)) • pauliOp s := by
    ext a b
    simp [tensorOp, pauliOp, Complex.real_smul, Finset.prod_mul_distrib]
  rw [e]
  rcases zz with a|a <;> simp [a, pauliOp]
end
end DDT
end

section
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD
namespace DDT
noncomputable section
variable {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
lemma mulSB (a b : A n) (X Y : HB →L[ℂ] HB) :
    tensorSB a X * tensorSB b Y = tensorSB (a*b) (X*Y) := by
  ext i j : 1
  simp [tensorSB, Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]

lemma traceSB (a : A n) (X : HB →L[ℂ] HB) :
    trace (tensorSB a X) = trace a • X := by
  simp [trace, tensorSB, Finset.sum_smul]

lemma select (s t : W n) (X : HB →L[ℂ] HB) (g : A n) (hg : g ∈ pauliGroup (Fin n)) :
    trace (sysOp (pauliOp s) * (sysOp gᴴ * tensorSB (pauliOp t) X * sysOp g)) =
    if t = s then (conjSign g (pauliOp s) : ℂ) • ((Fintype.card (Fin n → Bool) : ℂ) • X)
    else 0 := by
  simp only [sysOp, mulSB, one_mul, mul_one, traceSB]
  unfold conjSign
  by_cases e : gᴴ * pauliOp t * g = pauliOp t
  · rw [e]
    by_cases u : t = s
    · subst t
      simp [e, sq]
    · simp [u, orth s t u]
  · rw [(pm g hg t).resolve_left e, mul_neg, trace_neg]
    by_cases u : t = s
    · subst t
      simp [e, sq]
    · simp [u, orth s t u]

abbrev val {G : Subgroup (A n)ˣ} (g : G) : A n := ((g : (A n)ˣ) : A n)
lemma zeroSum (B : W n → (HB →L[ℂ] HB)) (G : Subgroup (A n)ˣ) [Fintype G]
    (hg : ∀ g : G, val g ∈ pauliGroup (Fin n)) (ht : twirl G (interaction B) = 0)
    (s : W n) (hs : Appears B s) : ∑ g : G, conjSign (val g) (pauliOp s) = 0 := by
  classical
  have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold twirl at ht
  rw [finsum_eq_sum_of_fintype] at ht
  have h := (smul_eq_zero.mp ht).resolve_left (inv_ne_zero hcard)
  have e := congrArg (fun X : SBOp n HB => trace (sysOp (pauliOp s) * X)) h
  simp only [interaction, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_zero, trace_zero] at e
  have pick (g : G) :
      (∑ t ∈ Finset.univ.filter (fun t : W n => t ≠ 0),
        trace (sysOp (pauliOp s) * (sysOp (val g)ᴴ * tensorSB (pauliOp t) (B t) * sysOp (val g)))) =
      (conjSign (val g) (pauliOp s) : ℂ) • ((Fintype.card (Fin n → Bool) : ℂ) • B s) := by
    simp_rw [fun t => select s t (B t) (val g) (hg g)]
    simp [hs.1]
  simp only [val] at pick
  simp_rw [pick] at e
  rw [← Finset.sum_smul] at e
  have nz : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Fin n → Bool)).ne'
  have z := (smul_eq_zero.mp e).resolve_right (smul_ne_zero nz hs.2)
  exact_mod_cast z
end
end DDT
end

section
open Necklace MeasureTheory HighOrderDD
namespace DDT
noncomputable section
def Flat {α : Type} (s : ℝ → α) (C : Finset ℝ) :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → (∀ t ∈ Set.Icc u v, t ∉ C) → s u = s v

theorem splitPower {K : ℕ} (bu : Antipodes K) (d : ℕ) (α : Type) [Fintype α]
    (ha : Fintype.card α = 2^d) (f : Fin K → ℝ → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∃ (C : Finset ℝ) (s : ℝ → α), C.card ≤ (2^d-1)*K ∧ (↑C : Set ℝ) ⊆ Set.Ioo 0 1 ∧
      Flat s C ∧ ∀ j (w : α → ℝ), Integrable (fun t => w (s t) * f j t) μ ∧
        (∫ t, w (s t) * f j t ∂μ) = ((∫ t, f j t ∂μ) / (2:ℝ)^d) * ∑ i, w i := by
  classical
  induction d generalizing α f with
  | zero =>
    obtain ⟨a,hu⟩ := Fintype.card_eq_one_iff.mp (by simpa using ha)
    refine ⟨∅,fun _ => a,by simp,by simp,fun _ _ _ _ _ _ => rfl,fun j w =>
      ⟨(hf j).const_mul _,?_⟩⟩
    rw [integral_const_mul, Finset.sum_eq_single a]
    · simp [mul_comm]
    · exact fun i _ h => (h (hu i)).elim
    · simp
  | succ d ih =>
    let β := Fin (2^d)
    let e : β ⊕ β ≃ α := Fintype.equivOfCardEq (by simp [β,ha,pow_succ,mul_two])
    obtain ⟨x,hx,hs⟩ := bisect bu f hf
    let U := pos x
    have hm := meas x
    obtain ⟨C,s,hC,iC,pC,bC⟩ := ih β (Fintype.card_fin _) (fun j => U.indicator (f j))
      (fun j => (hf j).indicator hm)
    obtain ⟨D,r,hD,iD,pD,bD⟩ := ih β (Fintype.card_fin _) (fun j => Uᶜ.indicator (f j))
      (fun j => (hf j).indicator hm.compl)
    let lab := fun t => e (if t ∈ U then Sum.inl (s t) else Sum.inr (r t))
    refine ⟨cuts x ∪ C ∪ D,lab,?_,?_,?_,?_⟩
    · have a := Finset.card_union_le (cuts x) C
      have b := Finset.card_union_le (cuts x ∪ C) D
      have := count x
      have eq : (2^(d+1)-1)*K = (2^d-1)*K + (2^d-1)*K + K := by
        rw [← Nat.add_mul, ← Nat.succ_mul]
        congr 1
        rw [pow_succ]
        have : 0 < 2^d := by positivity
        omega
      omega
    · intro t ht
      rcases Finset.mem_union.mp ht with h|h
      · rcases Finset.mem_union.mp h with h|h
        · exact (Finset.mem_filter.mp h).2
        · exact iC h
      · exact iD h
    · intro u v hu huv hv h
      simp only [Finset.mem_union,not_or] at h
      have a : u ∈ U ↔ v ∈ U := stable hx u v hu huv hv (fun t ht => (h t ht).1.1)
      have b := pC u v hu huv hv (fun t ht => (h t ht).1.2)
      have c := pD u v hu huv hv (fun t ht => (h t ht).2)
      simp only [lab,a,b,c]
    · intro j w
      obtain ⟨i,l⟩ := bC j (fun k => w (e (.inl k)))
      obtain ⟨k,m⟩ := bD j (fun k => w (e (.inr k)))
      have eq : (fun t => w (lab t) * f j t) =
          fun t => w (e (.inl (s t))) * U.indicator (f j) t +
                   w (e (.inr (r t))) * Uᶜ.indicator (f j) t := by
        funext t
        by_cases h : t ∈ U <;> simp [lab, Set.indicator,h]
      rw [eq]
      refine ⟨i.add k, ?_⟩
      rw [integral_add i k,l,m,← e.sum_comp w,Fintype.sum_sum_type,
        halves (hf j) hm (hs j), ← hs j,pow_succ]
      ring
variable {α : Type}
/-- Equal counts at ordered points imply the same set of preceding cuts. -/
private theorem same_segment {C : Finset ℝ} {s : ℝ → α} (hp : Flat s C)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (h : u ≤ v) (huc : u ∉ C)
    (he : segIndex (C.orderEmbOfFin rfl) u = segIndex (C.orderEmbOfFin rfl) v) :
    s u = s v := by
  let τ : Fin C.card → ℝ := C.orderEmbOfFin rfl
  let A := fun x => Finset.univ.filter (fun i => τ i ≤ x)
  have sub : A u ⊆ A v := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 h⟩
  have eq : A u = A v := Finset.eq_of_subset_of_card_le sub
    (show (A v).card = (A u).card from congrArg Fin.val he.symm).le
  apply hp u v hu h hv
  intro x hx hxc
  obtain ⟨i, rfl⟩ : x ∈ Set.range τ := by
    rw [show Set.range τ = ↑C from C.range_orderEmbOfFin rfl]
    exact hxc
  have hi : i ∈ A v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
  rw [← eq] at hi
  exact huc ((le_antisymm hx.1 (Finset.mem_filter.mp hi).2).symm ▸ hxc)

/-- Factor the schedule through the segment index off a finite null set. -/
theorem label_segments [Inhabited α] {C : Finset ℝ} {s : ℝ → α} (hp : Flat s C) :
    ∃ lab : Fin (C.card + 1) → α, ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 →
      lab (segIndex (C.orderEmbOfFin rfl) t) = s t := by
  classical
  let idx := segIndex (C.orderEmbOfFin rfl)
  let P := fun k t => t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∉ C ∧ idx t = k
  refine ⟨fun k => if h : ∃ t, P k t then s h.choose else default, ?_⟩
  have good : ∀ᵐ t : ℝ, t ∉ insert (1 : ℝ) (C : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using ((C.finite_toSet.insert 1).measure_zero volume)
  filter_upwards [good] with t ht h
  rw [Set.uIoc_of_le zero_le_one] at h
  simp only [Set.mem_insert_iff, not_or, Finset.mem_coe] at ht
  have lt := lt_of_le_of_ne h.2 ht.1
  have ex : ∃ u, P (idx t) u := ⟨t, ⟨h.1,lt⟩, ht.2, rfl⟩
  rw [dif_pos ex]
  obtain ⟨hu,huc,he⟩ := ex.choose_spec
  rcases le_total ex.choose t with l|l
  · exact same_segment hp hu.1 lt l huc he
  · exact (same_segment hp h.1 hu.2 l ht.2 he.symm).symm

end
end DDT
end
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD Necklace MeasureTheory DDT

theorem solution {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    [CompleteSpace HB] (H0 : SBOp n HB) (B : PauliWord (Fin n) → (HB →L[ℂ] HB))
    (_hB : ∀ s, IsSelfAdjoint (B s)) (G : Subgroup (Op (Fin n))ˣ)
    (hG : IsDecouplingGroup H0 (interaction B) G) (K : ℕ) (hK : 1 ≤ K) :
    ∃ L : ℕ, L ≤ (Nat.card G - 1) * K ∧ ∃ τ : Fin L → ℝ, IsPulseTimes τ ∧
      ∃ lab : Fin (L + 1) → G, ∀ s : PauliWord (Fin n), Appears B s → ∀ m < K,
        moment (switchingFn τ (fun ℓ => (((lab ℓ : G) : (Op (Fin n))ˣ) : Op (Fin n)))
          (pauliOp s)) m = 0 := by
  classical
  let _ : Finite G := hG.1
  let _ : Fintype G := Fintype.ofFinite G
  have hg (g : G) : DDT.val g ∈ pauliGroup (Fin n) := hG.2.1 g.val g.property
  have pg : IsPGroup 2 G := by
    intro g
    refine ⟨2, Subtype.ext (Units.ext ?_)⟩
    change (((g : (Op (Fin n))ˣ) ^ (2^2 : ℕ)) : (Op (Fin n))ˣ).val = 1
    rw [Units.val_pow_eq_pow_val]
    exact fourth _ (hg g)
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp pg
  have bu : Antipodes K := by
    cases K with
    | zero => omega
    | succ k => exact fromSphere (sphere_of_ham (n := k) (BorsukUlam.exists_eq_neg (k+1)))
  let f := fun (j : Fin K) (t : ℝ) => t ^ j.val
  have hf (j : Fin K) : Integrable (f j) μ :=
    ((show Continuous (f j) by unfold f; fun_prop).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  obtain ⟨C,s,hC,hi,hp,hbal⟩ := splitPower bu d G (by rw [← Nat.card_eq_fintype_card,hd]) f hf
  let _ : Inhabited G := ⟨1⟩
  obtain ⟨lab,hl⟩ := label_segments hp
  let τ : Fin C.card → ℝ := C.orderEmbOfFin rfl
  refine ⟨C.card,by rw [hd]; exact hC,τ,⟨(C.orderEmbOfFin rfl).strictMono,
    fun i => hi (C.orderEmbOfFin_mem rfl i)⟩,lab,?_⟩
  intro a ha m hm
  let w := fun g : G => conjSign (DDT.val g) (pauliOp a)
  have hw : ∑ g, w g = 0 := zeroSum B G hg hG.2.2.2 a ha
  have e := (hbal ⟨m,hm⟩ w).2
  rw [hw,mul_zero] at e
  unfold moment
  refine Eq.trans (intervalIntegral.integral_congr_ae
    (g := fun t => w (s t) * t^m) ?_) ?_
  · filter_upwards [hl] with t ht h
    exact congrArg (fun g => w g * t^m) (ht h)
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact e
