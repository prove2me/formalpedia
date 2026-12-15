-- Prove2me | solution 1 for GloriaOtto.Variance.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:21:43.069198+00:00
-- url     : https://prove2.me/submissions/008f657a-8dc5-4e1e-8292-3b38cca1419a

import Mathlib
import Definitions.hex_80.hex_f4.Def_GloriaOtto_Variance_Setup

open MeasureTheory ProbabilityTheory

open GloriaOtto.Variance

noncomputable section

namespace GOaux

abbrev E (d : ℕ) := lp (fun _ : Site d => ℝ) 2

lemma memℓp_two_iff {ι : Type*} (f : ι → ℝ) : Memℓp f 2 ↔ Summable (fun x => f x ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

lemma summable_sq {d : ℕ} (f : E d) : Summable (fun x => f x ^ 2) :=
  (memℓp_two_iff _).1 f.2

lemma norm_sq_eq {d : ℕ} (f : E d) : ‖f‖ ^ 2 = ∑' x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1; funext x; simp [sq]

def Gfun {d : ℕ} (a : Edge d → ℝ) (i : Fin d) (f : Site d → ℝ) : Site d → ℝ :=
  fun x => Real.sqrt (a (x, i)) * (f (x + unit i) - f x)

lemma Gfun_bound {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : Site d → ℝ) (x : Site d) :
    Gfun a i f x ^ 2 ≤ 2 * β * (f (x + unit i) ^ 2 + f x ^ 2) := by
  have h1 := (ha (x, i)).1
  have h2 := (ha (x, i)).2
  have h0 : 0 ≤ a (x, i) := by linarith
  unfold Gfun
  rw [mul_pow, Real.sq_sqrt h0]
  have : a (x, i) * (f (x + unit i) - f x) ^ 2 ≤ β * (f (x + unit i) - f x) ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  nlinarith [sq_nonneg (f (x + unit i) + f x), mul_nonneg (by linarith : (0:ℝ) ≤ β) (sq_nonneg (f (x + unit i) + f x))]

lemma summable_shift {d : ℕ} (f : E d) (i : Fin d) : Summable (fun x => f (x + unit i) ^ 2) :=
by
  have h := ((Equiv.addRight (unit i)).summable_iff (f := fun x : Site d => (f : Site d → ℝ) x ^ 2)).2
    (summable_sq f)
  exact h

lemma tsum_shift {d : ℕ} (f : E d) (i : Fin d) : ∑' x, f (x + unit i) ^ 2 = ∑' x, f x ^ 2 :=
  (Equiv.addRight (unit i)).tsum_eq (fun x : Site d => (f : Site d → ℝ) x ^ 2)

lemma Gfun_mem {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : E d) : Memℓp (Gfun a i f) 2 := by
  rw [memℓp_two_iff]
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => Gfun_bound hα ha i f x) ?_
  exact ((summable_shift f i).add (summable_sq f)).mul_left _

def GLin {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d) :
    E d →ₗ[ℝ] E d where
  toFun f := ⟨Gfun a i f, Gfun_mem hα ha i f⟩
  map_add' f g := by
    apply Subtype.ext; funext x
    show Gfun a i (⇑(f + g)) x = Gfun a i f x + Gfun a i g x
    simp only [Gfun, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c f := by
    apply Subtype.ext; funext x
    show Gfun a i (⇑(c • f)) x = c * Gfun a i f x
    simp only [Gfun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

def G {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d) :
    E d →L[ℝ] E d :=
  (GLin hα ha i).mkContinuous (4 * β + 1) (by
    intro f
    have hβ : 0 ≤ β := by have := ha (0, i); linarith [this.1, this.2]
    have h1 : ‖GLin hα ha i f‖ ^ 2 ≤ 4 * β * ‖f‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      calc ∑' x, (GLin hα ha i f) x ^ 2 ≤ ∑' x, 2 * β * (f (x + unit i) ^ 2 + f x ^ 2) :=
            Summable.tsum_le_tsum (fun x => Gfun_bound hα ha i f x)
              ((memℓp_two_iff _).1 (Gfun_mem hα ha i f))
              (((summable_shift f i).add (summable_sq f)).mul_left _)
        _ = 4 * β * ∑' x, f x ^ 2 := by
            rw [tsum_mul_left, (summable_shift f i).tsum_add (summable_sq f), tsum_shift]; ring
    have h2 : ‖GLin hα ha i f‖ ^ 2 ≤ ((4 * β + 1) * ‖f‖) ^ 2 := by
      nlinarith [sq_nonneg ‖f‖, mul_nonneg hβ (sq_nonneg ‖f‖), mul_nonneg (mul_nonneg hβ hβ) (sq_nonneg ‖f‖)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h2)

lemma G_apply {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (i : Fin d)
    (f : E d) (x : Site d) : G hα ha i f x = Real.sqrt (a (x, i)) * (f (x + unit i) - f x) := rfl

def B {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ) :
    E d →L[ℝ] E d →L[ℝ] ℝ :=
  T⁻¹ • innerSL ℝ + ∑ i, (innerSL ℝ).bilinearComp (G hα ha i) (G hα ha i)

lemma B_apply {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    B hα ha T u v = T⁻¹ * inner ℝ u v + ∑ i, inner ℝ (G hα ha i u) (G hα ha i v) := by
  simp only [B, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rfl

lemma B_hasSum {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    HasSum (fun x => T⁻¹ * u x * v x) (T⁻¹ * inner ℝ u v) ∧
    HasSum (fun x => ∑ i, grad v x i * a (x, i) * grad u x i)
      (∑ i, inner ℝ (G hα ha i u) (G hα ha i v)) := by
  constructor
  · have := (lp.hasSum_inner u v).mul_left T⁻¹
    have e : (fun x => T⁻¹ * u x * v x) = fun i => T⁻¹ * inner ℝ (u i) (v i) := by
      funext x; simp; ring
    rw [e]; exact this
  · refine hasSum_sum (fun i _ => ?_)
    have := lp.hasSum_inner (𝕜 := ℝ) (G hα ha i u) (G hα ha i v)
    have e : (fun x => grad v x i * a (x, i) * grad u x i)
        = fun x => inner ℝ (G hα ha i u x) (G hα ha i v x) := by
      funext x
      have h0 : 0 ≤ a (x, i) := by linarith [(ha (x, i)).1]
      simp only [G_apply, grad]
      simp
      have := Real.mul_self_sqrt h0
      linear_combination (-(v (x + unit i) - v x) * (u (x + unit i) - u x)) * this
    rw [e]; exact this

lemma B_tsum {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (u v : E d) :
    ∑' x, T⁻¹ * u x * v x + ∑' x, ∑ i, grad v x i * a (x, i) * grad u x i = B hα ha T u v := by
  rw [B_apply, (B_hasSum hα ha T u v).1.tsum_eq, (B_hasSum hα ha T u v).2.tsum_eq]

lemma B_coercive {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ)
    (hT : 0 < T) (u : E d) : T⁻¹ * ‖u‖ * ‖u‖ ≤ B hα ha T u u := by
  rw [B_apply, real_inner_self_eq_norm_sq]
  have : 0 ≤ ∑ i, inner ℝ (G hα ha i u) (G hα ha i u) :=
    Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
  nlinarith


def δ {d : ℕ} (z : Site d) : E d := lp.single 2 z (1 : ℝ)

lemma inner_δ_left {d : ℕ} (z : Site d) (v : E d) : inner ℝ (δ z) v = v z := by
  simp [δ, lp.inner_single_left]

lemma inner_δ_right {d : ℕ} (z : Site d) (v : E d) : inner ℝ v (δ z) = v z := by
  rw [real_inner_comm, inner_δ_left]

lemma δ_apply {d : ℕ} (z x : Site d) : (δ z : E d) x = if x = z then 1 else 0 := by
  simp [δ, lp.single_apply, Pi.single_apply]

lemma unit_ne {d : ℕ} (j : Fin d) : unit j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [unit] at this

section
variable {d : ℕ} {a : Edge d → ℝ} {α β : ℝ} (hα : 0 < α) (ha : InA α β a) (T : ℝ) (hT : 0 < T)

lemma B_symm (u v : E d) : B hα ha T u v = B hα ha T v u := by
  rw [B_apply, B_apply, real_inner_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)

lemma Gi_δ (u : E d) (z : Site d) (j : Fin d) :
    inner ℝ (G hα ha j u) (G hα ha j (δ z))
      = a (z, j) * (u z - u (z + unit j)) + a (z - unit j, j) * (u z - u (z - unit j)) := by
  have h1 : HasSum (fun x => grad (δ z : E d) x j * a (x, j) * grad u x j)
      (inner ℝ (G hα ha j u) (G hα ha j (δ z))) := by
    have := lp.hasSum_inner (𝕜 := ℝ) (G hα ha j u) (G hα ha j (δ z))
    have e : (fun x => grad (δ z : E d) x j * a (x, j) * grad u x j)
        = fun x => inner ℝ (G hα ha j u x) (G hα ha j (δ z) x) := by
      funext x
      have h0 : 0 ≤ a (x, j) := by linarith [(ha (x, j)).1]
      simp only [G_apply, grad]
      simp
      have := Real.mul_self_sqrt h0
      linear_combination (-((δ z : E d) (x + unit j) - (δ z : E d) x) * (u (x + unit j) - u x)) * this
    rw [e]; exact this
  have hne : z - unit j ≠ z := by
    intro h
    exact unit_ne j (by simpa using h)
  have hne2 : z + unit j ≠ z := by
    intro h
    exact unit_ne j (by simpa using h)
  have h2 : HasSum (fun x => grad (δ z : E d) x j * a (x, j) * grad u x j)
      (∑ x ∈ ({z - unit j, z} : Finset (Site d)), grad (δ z : E d) x j * a (x, j) * grad u x j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hx1 : x + unit j ≠ z := fun h => hx.1 (eq_sub_of_add_eq h)
    simp [grad, δ_apply, hx1, hx.2]
  rw [h1.unique h2, Finset.sum_pair hne]
  simp [grad, δ_apply, hne, hne2]
  ring

lemma B_δ (u : E d) (z : Site d) :
    B hα ha T u (δ z) = T⁻¹ * u z + ∑ j, a (z, j) * (u z - u (z + unit j))
      + ∑ j, a (z - unit j, j) * (u z - u (z - unit j)) := by
  rw [B_apply, inner_δ_right, Finset.sum_congr rfl (fun j _ => Gi_δ hα ha u z j),
    Finset.sum_add_distrib]
  ring

include hT in
lemma MP (u : E d) (z₀ : Site d) (h : 0 < u z₀) :
    ∃ z, u z₀ ≤ u z ∧ (∀ x, u x ≤ u z) ∧ 0 < B hα ha T u (δ z) := by
  have apos : ∀ e, 0 ≤ a e := fun e => by linarith [(ha e).1]
  have hfin : {x | u z₀ ≤ u x}.Finite := by
    have ht := (summable_sq u).tendsto_cofinite_zero
    have hev : ∀ᶠ x in Filter.cofinite, u x ^ 2 < u z₀ ^ 2 :=
      ht.eventually (Iio_mem_nhds (pow_pos h 2))
    have : {x | ¬ (u x ^ 2 < u z₀ ^ 2)}.Finite := Filter.eventually_cofinite.1 hev
    refine this.subset (fun x hx => ?_)
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact not_lt.2 (pow_le_pow_left₀ h.le hx 2)
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image _ (fun x => u x) hfin ⟨z₀, (le_refl _ : u z₀ ≤ u z₀)⟩
  have hglob : ∀ x, u x ≤ u z := by
    intro x
    by_cases hx : u z₀ ≤ u x
    · exact hmax x hx
    · exact le_trans (le_of_lt (not_le.1 hx)) hz
  refine ⟨z, hz, hglob, ?_⟩
  rw [B_δ]
  have h1 : 0 ≤ ∑ j, a (z, j) * (u z - u (z + unit j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hglob _)))
  have h2 : 0 ≤ ∑ j, a (z - unit j, j) * (u z - u (z - unit j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hglob _)))
  have h3 : 0 < T⁻¹ * u z := mul_pos (inv_pos.2 hT) (lt_of_lt_of_le h hz)
  linarith

include hT in
lemma coer : IsCoercive (B hα ha T) := ⟨T⁻¹, inv_pos.2 hT, B_coercive hα ha T hT⟩

def sol (f : E d) : E d := (coer hα ha T hT).continuousLinearEquivOfBilin.symm f

lemma B_sol (f v : E d) : B hα ha T (sol hα ha T hT f) v = inner ℝ f v := by
  rw [← IsCoercive.continuousLinearEquivOfBilin_apply (coer hα ha T hT)]
  unfold sol
  rw [ContinuousLinearEquiv.apply_symm_apply]

lemma sol_symm (f g : E d) :
    inner ℝ f (sol hα ha T hT g) = inner ℝ g (sol hα ha T hT f) := by
  rw [← B_sol hα ha T hT f, ← B_sol hα ha T hT g, B_symm]

lemma sol_sub (f g : E d) :
    sol hα ha T hT (f - g) = sol hα ha T hT f - sol hα ha T hT g := by
  unfold sol; exact map_sub _ _ _

lemma green_key (y : Site d) (g : E d) :
    IsGreen a T y g ↔ ∀ v : E d, B hα ha T g v = v y := by
  constructor
  · intro h v
    rw [← B_tsum]; exact h.2 v (summable_sq v)
  · intro h
    refine ⟨summable_sq g, fun v hv => ?_⟩
    have := h ⟨v, (memℓp_two_iff v).2 hv⟩
    rw [← B_tsum] at this; exact this

lemma isGreen_sol (y : Site d) : IsGreen a T y (sol hα ha T hT (δ y)) := by
  refine (green_key hα ha T y _).2 ?_
  intro v
  rw [B_sol, inner_δ_left]

lemma green_unique (y : Site d) (g : Site d → ℝ) (hg : IsGreen a T y g) :
    g = sol hα ha T hT (δ y) := by
  have hgm : Memℓp g 2 := (memℓp_two_iff g).2 hg.1
  set g' : E d := ⟨g, hgm⟩
  have h1 : ∀ v : E d, B hα ha T g' v = v y := (green_key hα ha T y g').1 hg
  have h2 : (coer hα ha T hT).continuousLinearEquivOfBilin g' = δ y := by
    apply ext_inner_right ℝ
    intro v
    rw [IsCoercive.continuousLinearEquivOfBilin_apply, h1, inner_δ_left]
  have h3 : g' = sol hα ha T hT (δ y) := by
    unfold sol
    rw [← h2, ContinuousLinearEquiv.symm_apply_apply]
  rw [← h3]

include hα ha hT in
lemma green_exu (y : Site d) : ∃! g : Site d → ℝ, IsGreen a T y g :=
  ⟨_, isGreen_sol hα ha T hT y, fun g hg => green_unique hα ha T hT y g hg⟩

lemma greenT_eq (x y : Site d) : greenT a T x y = sol hα ha T hT (δ y) x := by
  have hex := green_exu hα ha T hT y
  unfold greenT
  rw [dif_pos hex]
  exact congrFun (green_unique hα ha T hT y _ hex.exists.choose_spec) x

/-- The Green function attains its maximum at the pole. -/
lemma lemM (q z : Site d) : sol hα ha T hT (δ q) z ≤ sol hα ha T hT (δ q) q := by
  set g := sol hα ha T hT (δ q) with hg
  have hq : 0 ≤ g q := by
    have h1 : B hα ha T g g = g q := by rw [hg, B_sol, inner_δ_left]
    have h2 := B_coercive hα ha T hT g
    have : 0 ≤ T⁻¹ * ‖g‖ * ‖g‖ := by
      have := inv_pos.2 hT
      positivity
    linarith
  by_cases hz : g z ≤ 0
  · linarith
  · obtain ⟨z', hz1, hz2, hz3⟩ := MP hα ha T hT g z (not_le.1 hz)
    rw [hg, B_sol, inner_δ_left, δ_apply] at hz3
    by_cases e : q = z'
    · rw [e]; exact hz2 z
    · rw [if_neg e] at hz3; exact absurd hz3 (lt_irrefl _)

lemma lemN (p q : Site d) : sol hα ha T hT (δ p - δ q) q ≤ 0 := by
  rw [sol_sub]
  have h1 : sol hα ha T hT (δ p) q = sol hα ha T hT (δ q) p := by
    rw [← inner_δ_left q, ← inner_δ_left p, sol_symm]
  have h2 := lemM hα ha T hT q p
  show sol hα ha T hT (δ p) q - sol hα ha T hT (δ q) q ≤ 0
  linarith

lemma rhs_pq (p q z : Site d) :
    inner ℝ (δ p - δ q) (δ z) = (if z = p then (1:ℝ) else 0) - (if z = q then 1 else 0) := by
  rw [inner_sub_left, inner_δ_right, inner_δ_right, δ_apply, δ_apply]

include hα in
lemma lemP (q : Site d) (i : Fin d) (y : Site d)
    (h : 0 < sol hα ha T hT (δ (q + unit i) - δ q) y) :
    sol hα ha T hT (δ (q + unit i) - δ q) y ≤ 1 / α := by
  have apos : ∀ e, 0 ≤ a e := fun e => by linarith [(ha e).1]
  set w := sol hα ha T hT (δ (q + unit i) - δ q) with hw
  obtain ⟨z, hz1, hz2, hz3⟩ := MP hα ha T hT w y h
  have hzp : z = q + unit i := by
    by_contra hne
    rw [hw, B_sol, rhs_pq, if_neg hne] at hz3
    split_ifs at hz3 <;> linarith
  subst hzp
  have hB : B hα ha T w (δ (q + unit i)) ≤ 1 := by
    rw [hw, B_sol, rhs_pq, if_pos rfl]
    split_ifs <;> linarith
  rw [B_δ] at hB
  have h1 : 0 ≤ ∑ j, a (q + unit i, j) * (w (q + unit i) - w (q + unit i + unit j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hz2 _)))
  have h2 : a (q + unit i - unit i, i) * (w (q + unit i) - w (q + unit i - unit i))
      ≤ ∑ j, a (q + unit i - unit j, j) * (w (q + unit i) - w (q + unit i - unit j)) :=
    Finset.single_le_sum (f := fun j => a (q + unit i - unit j, j) * (w (q + unit i) - w (q + unit i - unit j)))
      (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hz2 _))) (Finset.mem_univ i)
  rw [add_sub_cancel_right] at h2
  have h3 : 0 < T⁻¹ * w (q + unit i) := mul_pos (inv_pos.2 hT) (lt_of_lt_of_le h hz1)
  have h4 : w q ≤ 0 := lemN hα ha T hT (q + unit i) q
  have h5 : α ≤ a (q, i) := (ha (q, i)).1
  have h6 : α * (w (q + unit i) - w q) ≤ a (q, i) * (w (q + unit i) - w q) :=
    mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 (hz2 _))
  rw [le_div_iff₀ hα]
  nlinarith

include hα in
lemma lemP' (q : Site d) (i : Fin d) (y : Site d)
    (h : 0 < sol hα ha T hT (δ q - δ (q + unit i)) y) :
    sol hα ha T hT (δ q - δ (q + unit i)) y ≤ 1 / α := by
  have apos : ∀ e, 0 ≤ a e := fun e => by linarith [(ha e).1]
  set w := sol hα ha T hT (δ q - δ (q + unit i)) with hw
  obtain ⟨z, hz1, hz2, hz3⟩ := MP hα ha T hT w y h
  have hzp : z = q := by
    by_contra hne
    rw [hw, B_sol, rhs_pq, if_neg hne] at hz3
    split_ifs at hz3 <;> linarith
  subst hzp
  have hB : B hα ha T w (δ z) ≤ 1 := by
    rw [hw, B_sol, rhs_pq, if_pos rfl]
    split_ifs <;> linarith
  rw [B_δ] at hB
  have h1 : 0 ≤ ∑ j, a (z - unit j, j) * (w z - w (z - unit j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hz2 _)))
  have h2 : a (z, i) * (w z - w (z + unit i))
      ≤ ∑ j, a (z, j) * (w z - w (z + unit j)) :=
    Finset.single_le_sum (f := fun j => a (z, j) * (w z - w (z + unit j)))
      (fun j _ => mul_nonneg (apos _) (sub_nonneg.2 (hz2 _))) (Finset.mem_univ i)
  have h3 : 0 < T⁻¹ * w z := mul_pos (inv_pos.2 hT) (lt_of_lt_of_le h hz1)
  have h4 : w (z + unit i) ≤ 0 := lemN hα ha T hT z (z + unit i)
  have h5 : α ≤ a (z, i) := (ha (z, i)).1
  have h6 : α * (w z - w (z + unit i)) ≤ a (z, i) * (w z - w (z + unit i)) :=
    mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 (hz2 _))
  rw [le_div_iff₀ hα]
  nlinarith

include hα ha hT in
lemma grad_green_bound (x y : Site d) (i : Fin d) :
    |greenT a T (x + unit i) y - greenT a T x y| ≤ 1 / α := by
  rw [greenT_eq hα ha T hT, greenT_eq hα ha T hT]
  have e1 : sol hα ha T hT (δ y) (x + unit i) - sol hα ha T hT (δ y) x
      = sol hα ha T hT (δ (x + unit i) - δ x) y := by
    rw [← inner_δ_left (x + unit i), ← inner_δ_left x, ← inner_sub_left, sol_symm, inner_δ_left]
  have e2 : sol hα ha T hT (δ (x + unit i) - δ x) y = - sol hα ha T hT (δ x - δ (x + unit i)) y := by
    rw [sol_sub, sol_sub]
    show sol hα ha T hT (δ (x + unit i)) y - sol hα ha T hT (δ x) y
      = -(sol hα ha T hT (δ x) y - sol hα ha T hT (δ (x + unit i)) y)
    ring
  have hpos : 0 < 1 / α := by positivity
  rw [e1, abs_le]
  constructor
  · by_cases h : 0 < sol hα ha T hT (δ x - δ (x + unit i)) y
    · have := lemP' hα ha T hT x i y h
      rw [e2]; linarith
    · rw [e2]; linarith
  · by_cases h : 0 < sol hα ha T hT (δ (x + unit i) - δ x) y
    · exact lemP hα ha T hT x i y h
    · linarith

end

end GOaux

open GOaux

theorem solution (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C : ℝ, ∀ a : Edge d → ℝ, InA α β a → ∀ T : ℝ, 0 < T → ∀ x y : Site d,
      Real.sqrt (sqNorm (fun i => greenT a T (x + unit i) y - greenT a T x y)) ≤ C := by
  refine ⟨Real.sqrt (d * (1 / α) ^ 2), fun a ha T hT x y => Real.sqrt_le_sqrt ?_⟩
  unfold sqNorm
  calc ∑ i, (greenT a T (x + unit i) y - greenT a T x y) ^ 2
      ≤ ∑ _i : Fin d, (1 / α) ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (grad_green_bound hα ha T hT x y i) 2)
    _ = d * (1 / α) ^ 2 := by simp
