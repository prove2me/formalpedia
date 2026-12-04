-- Prove2me | solution 1 for OptLocalHamSim.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:56:04.961468+00:00
-- url     : https://prove2.me/submissions/e37d6834-d3d1-453b-b3b7-a1bf15656e1c

import Mathlib
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_6c.hex_35.Def_OptLocalHamSim_Summand
import Definitions.hex_41.hex_ce.Def_OptLocalHamSim_suzuki
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData

section
namespace OptLocalHamSim.Dev.Suz

open NormedSpace
open scoped Nat

variable {A : Type*} [CStarAlgebra A]

/-- `f s = O(|s|^n)` on every bounded interval. -/
def Ord (n : ℕ) (f : ℝ → A) : Prop := ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℝ, |s| ≤ R → ‖f s‖ ≤ C * |s| ^ n

theorem Ord.add {n : ℕ} {f g : ℝ → A} (hf : Ord n f) (hg : Ord n g) :
    Ord n (fun s => f s + g s) := by
  intro R
  obtain ⟨C, hC⟩ := hf R
  obtain ⟨C', hC'⟩ := hg R
  refine ⟨C + C', fun s hs => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC s hs) (hC' s hs))

theorem Ord.neg {n : ℕ} {f : ℝ → A} (hf : Ord n f) : Ord n (fun s => - f s) := by
  intro R
  obtain ⟨C, hC⟩ := hf R
  exact ⟨C, fun s hs => by simpa using hC s hs⟩

theorem Ord.sub {n : ℕ} {f g : ℝ → A} (hf : Ord n f) (hg : Ord n g) :
    Ord n (fun s => f s - g s) := by
  have := hf.add hg.neg
  simpa only [← sub_eq_add_neg] using this

theorem Ord.congr {n : ℕ} {f g : ℝ → A} (hf : Ord n f) (h : ∀ s, f s = g s) : Ord n g := by
  have : f = g := funext h
  exact this ▸ hf

theorem Ord.zero (n : ℕ) : Ord n (fun _ => (0 : A)) :=
  fun _ => ⟨0, fun s _ => by simp⟩

theorem Ord.mul {m n : ℕ} {f g : ℝ → A} (hf : Ord m f) (hg : Ord n g) :
    Ord (m + n) (fun s => f s * g s) := by
  intro R
  obtain ⟨C, hC⟩ := hf R
  obtain ⟨C', hC'⟩ := hg R
  refine ⟨C * C', fun s hs => ?_⟩
  have h1 := hC s hs
  have h2 := hC' s hs
  calc ‖f s * g s‖ ≤ ‖f s‖ * ‖g s‖ := norm_mul_le _ _
    _ ≤ (C * |s| ^ m) * (C' * |s| ^ n) :=
        mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    _ = C * C' * |s| ^ (m + n) := by rw [pow_add]; ring

theorem Ord.mono {m n : ℕ} {f : ℝ → A} (hf : Ord n f) (h : m ≤ n) : Ord m f := by
  intro R
  obtain ⟨C, hC⟩ := hf R
  refine ⟨max C 0 * (max R 0) ^ (n - m), fun s hs => ?_⟩
  have hs' : |s| ≤ max R 0 := hs.trans (le_max_left _ _)
  calc ‖f s‖ ≤ C * |s| ^ n := hC s hs
    _ ≤ max C 0 * |s| ^ n := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C 0 * (|s| ^ (n - m) * |s| ^ m) := by
        rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ max C 0 * ((max R 0) ^ (n - m) * |s| ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs' _) (by positivity)
    _ = max C 0 * (max R 0) ^ (n - m) * |s| ^ m := by ring

theorem Ord.of_continuous {f : ℝ → A} (hf : Continuous f) : Ord 0 f := by
  intro R
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun s hs => ?_⟩
  rw [pow_zero, mul_one]
  exact hC s (abs_le.mp hs)

theorem Ord.const (E : A) : Ord 0 (fun _ : ℝ => E) := Ord.of_continuous continuous_const

theorem Ord.mul_bdd {m : ℕ} {f g : ℝ → A} (hf : Ord m f) (hg : Ord 0 g) :
    Ord m (fun s => f s * g s) := by simpa using hf.mul hg

theorem Ord.bdd_mul {m : ℕ} {f g : ℝ → A} (hg : Ord 0 g) (hf : Ord m f) :
    Ord m (fun s => g s * f s) := by simpa using hg.mul hf

theorem Ord.pow_smul (n : ℕ) (E : A) : Ord n (fun s : ℝ => s ^ n • E) := by
  intro R
  refine ⟨‖E‖, fun s _ => ?_⟩
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]

theorem Ord.pow_smul_fun {m k : ℕ} {g : ℝ → A} (hg : Ord k g) :
    Ord (m + k) (fun s : ℝ => s ^ m • g s) := by
  intro R
  obtain ⟨C, hC⟩ := hg R
  refine ⟨C, fun s hs => ?_⟩
  rw [norm_smul, norm_pow, Real.norm_eq_abs, pow_add]
  calc |s| ^ m * ‖g s‖ ≤ |s| ^ m * (C * |s| ^ k) :=
        mul_le_mul_of_nonneg_left (hC s hs) (by positivity)
    _ = C * (|s| ^ m * |s| ^ k) := by ring

theorem Ord.sum {ι : Type*} (t : Finset ι) {n : ℕ} {f : ι → ℝ → A} (h : ∀ i ∈ t, Ord n (f i)) :
    Ord n (fun s => ∑ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Ord.zero (A := A) n
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Ord.comp_mul {n : ℕ} {f : ℝ → A} (hf : Ord n f) (c : ℝ) : Ord n (fun s => f (c * s)) := by
  intro R
  obtain ⟨C, hC⟩ := hf (|c| * R)
  refine ⟨C * |c| ^ n, fun s hs => ?_⟩
  have : |c * s| ≤ |c| * R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  refine (hC _ this).trans (le_of_eq ?_)
  rw [abs_mul, mul_pow]; ring

theorem norm_le_of_deriv {g g' : ℝ → A} (hg : ∀ t, HasDerivAt g (g' t) t) (g0 : g 0 = 0)
    (s C : ℝ) (hC : ∀ t, |t| ≤ |s| → ‖g' t‖ ≤ C) : ‖g s‖ ≤ C * |s| := by
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) s, |t| ≤ |s| := by
    intro t ht
    have := Set.abs_sub_left_of_mem_uIcc ht
    simpa using this
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.uIcc (0 : ℝ) s)
    (f := g) (f' := g') (C := C) (x := 0) (y := s)
    (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => hC t (hmem t ht)) (convex_uIcc _ _)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [g0] using this

theorem Ord.of_deriv {n : ℕ} {g g' : ℝ → A} (hg : ∀ t, HasDerivAt g (g' t) t) (g0 : g 0 = 0)
    (h : Ord n g') : Ord (n + 1) g := by
  intro R
  obtain ⟨C, hC⟩ := h R
  refine ⟨max C 0, fun s hs => ?_⟩
  have := norm_le_of_deriv hg g0 s (max C 0 * |s| ^ n) (fun t ht => by
    refine (hC t (ht.trans hs)).trans ?_
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
      (le_max_right _ _))
  rw [pow_succ, ← mul_assoc]
  exact this

theorem poly_zero (N : ℕ) (a : ℕ → A) (h : Ord N (fun s => ∑ j ∈ Finset.range N, s ^ j • a j)) :
    ∀ j < N, a j = 0 := by
  induction N generalizing a with
  | zero => intro j hj; omega
  | succ N ih =>
    have h0 : a 0 = 0 := by
      obtain ⟨C, hC⟩ := h 0
      have := hC 0 (by simp)
      dsimp only at this
      rw [Finset.sum_range_succ'] at this
      simpa using this
    have hs : ∀ s : ℝ, ∑ j ∈ Finset.range (N + 1), s ^ j • a j
        = s • ∑ j ∈ Finset.range N, s ^ j • a (j + 1) := by
      intro s
      rw [Finset.sum_range_succ', h0, smul_zero, add_zero, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, pow_succ']
    have h' : Ord N (fun s => ∑ j ∈ Finset.range N, s ^ j • a (j + 1)) := by
      intro R
      obtain ⟨C, hC⟩ := h (max R 1)
      refine ⟨C, fun s hs' => ?_⟩
      set g : ℝ → A := fun s => ∑ j ∈ Finset.range N, s ^ j • a (j + 1) with hg
      have hcont : Continuous g := by
        rw [hg]; fun_prop
      have key : ∀ t : ℝ, t ≠ 0 → |t| ≤ max R 1 → ‖g t‖ ≤ C * |t| ^ N := by
        intro t ht ht'
        have := hC t ht'
        dsimp only at this
        rw [hs t, norm_smul, Real.norm_eq_abs, pow_succ'] at this
        have hpos : 0 < |t| := abs_pos.mpr ht
        have e : C * (|t| * |t| ^ N) = |t| * (C * |t| ^ N) := by ring
        rw [e] at this
        exact le_of_mul_le_mul_left this hpos
      change ‖g s‖ ≤ C * |s| ^ N
      by_cases h00 : s = 0
      · subst h00
        have t1 : Filter.Tendsto (fun t => ‖g t‖) (nhdsWithin 0 {0}ᶜ) (nhds ‖g 0‖) :=
          (hcont.norm.tendsto 0).mono_left nhdsWithin_le_nhds
        have t2 : Filter.Tendsto (fun t : ℝ => C * |t| ^ N) (nhdsWithin 0 {0}ᶜ)
            (nhds (C * |(0:ℝ)| ^ N)) := by
          have : Continuous (fun t : ℝ => C * |t| ^ N) := by fun_prop
          exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto t1 t2 ?_
        have hnb : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, |t| ≤ 1 := by
          apply nhdsWithin_le_nhds
          have : Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
          filter_upwards [this] with t ht
          exact abs_le.mpr ht
        filter_upwards [hnb, self_mem_nhdsWithin] with t ht ht0
        exact key t ht0 (ht.trans (le_max_right _ _))
      · exact key s h00 (hs'.trans (le_max_left _ _))
    have := ih (fun j => a (j + 1)) h'
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact this j (by omega)

theorem coeff_zero_of_ord {m : ℕ} {E : A} (h : Ord (m + 1) (fun s : ℝ => s ^ m • E)) : E = 0 := by
  have := poly_zero (m + 1) (fun j => if j = m then E else 0) (h.congr fun s => by
    simp [Finset.sum_ite_eq']) m (by omega)
  simpa using this

/-! ### Taylor jets -/

theorem hasDerivAt_expc (X : A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • X)) (X * exp (s • X)) s :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s

theorem continuous_expc (X : A) : Continuous (fun t : ℝ => exp (t • X)) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_expc X s).continuousAt

theorem hasDerivAt_taylor (N : ℕ) (a : ℕ → A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), t ^ n • ((n ! : ℝ)⁻¹ • a n))
      (∑ n ∈ Finset.range N, s ^ n • ((n ! : ℝ)⁻¹ • a (n + 1))) s := by
  have : ∀ n ∈ Finset.range (N + 1), HasDerivAt (fun t : ℝ => t ^ n • ((n ! : ℝ)⁻¹ • a n))
      (((n : ℝ) * s ^ (n - 1)) • ((n ! : ℝ)⁻¹ • a n)) s :=
    fun n _ => (hasDerivAt_pow n s).smul_const _
  refine (HasDerivAt.fun_sum this).congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem exp_jet (X : A) (N : ℕ) :
    Ord N (fun s : ℝ => exp (s • X) - ∑ n ∈ Finset.range N, s ^ n • ((n ! : ℝ)⁻¹ • X ^ n)) := by
  induction N with
  | zero => simpa using Ord.of_continuous (continuous_expc X)
  | succ N ih =>
    refine Ord.of_deriv (g' := fun s => X * (exp (s • X) -
        ∑ n ∈ Finset.range N, s ^ n • ((n ! : ℝ)⁻¹ • X ^ n))) (fun s => ?_) ?_ ?_
    · refine ((hasDerivAt_expc X s).sub (hasDerivAt_taylor N (fun n => X ^ n) s)).congr_deriv ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    · simp [Finset.sum_range_succ', exp_zero]
    · exact (Ord.const X).bdd_mul ih

theorem exp_ord_one (X : A) : Ord 1 (fun s : ℝ => exp (s • X) - 1) := by
  refine (exp_jet X 1).congr fun s => ?_
  simp

theorem exp_ord_two (X : A) : Ord 2 (fun s : ℝ => exp (s • X) - 1 - s • X) := by
  refine (exp_jet X 2).congr fun s => ?_
  simp [Finset.sum_range_succ, sub_sub]

def Smooth (f : ℝ → A) : Prop :=
  ∀ N, ∃ a : ℕ → A, Ord N (fun s => f s - ∑ n ∈ Finset.range N, s ^ n • a n)

theorem Smooth.exp (X : A) : Smooth (fun s : ℝ => NormedSpace.exp (s • X)) :=
  fun N => ⟨_, exp_jet X N⟩

theorem poly_bdd (N : ℕ) (a : ℕ → A) : Ord 0 (fun s : ℝ => ∑ n ∈ Finset.range N, s ^ n • a n) :=
  Ord.of_continuous (by fun_prop)

theorem Smooth.bdd {f : ℝ → A} (hf : Smooth f) : Ord 0 f := by
  obtain ⟨a, ha⟩ := hf 0
  simpa using ha

theorem Smooth.mul {f g : ℝ → A} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun s => f s * g s) := by
  intro N
  obtain ⟨a, ha⟩ := hf N
  obtain ⟨b, hb⟩ := hg N
  let I := Finset.range N ×ˢ Finset.range N
  refine ⟨fun n => ∑ x ∈ I.filter (fun x => x.1 + x.2 = n), a x.1 * b x.2, ?_⟩
  have h1 : Ord N (fun s => (f s - ∑ n ∈ Finset.range N, s ^ n • a n) * g s) :=
    ha.mul_bdd hg.bdd
  have h2 : Ord N (fun s => (∑ n ∈ Finset.range N, s ^ n • a n) *
      (g s - ∑ n ∈ Finset.range N, s ^ n • b n)) := (poly_bdd N a).bdd_mul hb
  have h3 : Ord N (fun s : ℝ => ∑ x ∈ I.filter (fun x => ¬ x.1 + x.2 < N),
      s ^ (x.1 + x.2) • (a x.1 * b x.2)) := by
    refine Ord.sum _ fun x hx => (Ord.pow_smul _ _).mono ?_
    simp only [Finset.mem_filter] at hx
    omega
  refine ((h1.add h2).add h3).congr fun s => ?_
  have hprod : (∑ n ∈ Finset.range N, s ^ n • a n) * (∑ n ∈ Finset.range N, s ^ n • b n)
      = ∑ x ∈ I, s ^ (x.1 + x.2) • (a x.1 * b x.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun x => x.1 + x.2 < N)
    (fun x => s ^ (x.1 + x.2) • (a x.1 * b x.2))
  have hlow : ∑ x ∈ I.filter (fun x => x.1 + x.2 < N), s ^ (x.1 + x.2) • (a x.1 * b x.2)
      = ∑ n ∈ Finset.range N, s ^ n •
          ∑ x ∈ I.filter (fun x => x.1 + x.2 = n), a x.1 * b x.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
      (t := Finset.range N) (fun x hx => by
        simp only [Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.smul_sum, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun x hx => ?_
    · ext x
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      constructor
      · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by omega, h'⟩
    · simp only [Finset.mem_filter] at hx
      rw [hx.2]
  rw [← hlow]
  rw [← hsplit] at hprod
  have e : ∑ x ∈ I.filter (fun x => x.1 + x.2 < N), s ^ (x.1 + x.2) • (a x.1 * b x.2)
      = (∑ n ∈ Finset.range N, s ^ n • a n) * (∑ n ∈ Finset.range N, s ^ n • b n)
        - ∑ x ∈ I.filter (fun x => ¬ x.1 + x.2 < N), s ^ (x.1 + x.2) • (a x.1 * b x.2) := by
    rw [hprod, add_sub_cancel_right]
  rw [e]
  noncomm_ring

theorem Smooth.sub {f g : ℝ → A} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun s => f s - g s) := by
  intro N
  obtain ⟨a, ha⟩ := hf N
  obtain ⟨b, hb⟩ := hg N
  refine ⟨fun n => a n - b n, (ha.sub hb).congr fun s => ?_⟩
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

theorem Smooth.comp_mul {f : ℝ → A} (hf : Smooth f) (c : ℝ) : Smooth (fun s => f (c * s)) := by
  intro N
  obtain ⟨a, ha⟩ := hf N
  refine ⟨fun n => c ^ n • a n, (ha.comp_mul c).congr fun s => ?_⟩
  simp only [smul_smul, mul_pow, mul_comm]

theorem Smooth.leading {f : ℝ → A} (hf : Smooth f) {m : ℕ} (h : Ord m f) :
    ∃ E, Ord (m + 1) (fun s => f s - s ^ m • E) := by
  obtain ⟨a, ha⟩ := hf (m + 1)
  have h1 : Ord m (fun s : ℝ => ∑ n ∈ Finset.range m, s ^ n • a n) := by
    refine ((h.sub (ha.mono (Nat.le_succ m))).sub (Ord.pow_smul m (a m))).congr fun s => ?_
    rw [Finset.sum_range_succ]; abel
  have h0 := poly_zero m a h1
  refine ⟨a m, ha.congr fun s => ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  intro n hn
  rw [h0 n (Finset.mem_range.mp hn), smul_zero]

/-! ### Product formulas -/

variable {γ : Type*}

noncomputable def word (X : γ → A) (l : List (ℝ × γ)) (s : ℝ) : A :=
  (l.map fun g => exp ((g.1 * s) • X g.2)).prod

@[simp] theorem word_nil (X : γ → A) (s : ℝ) : word X [] s = 1 := rfl

theorem word_cons (X : γ → A) (g : ℝ × γ) (l : List (ℝ × γ)) (s : ℝ) :
    word X (g :: l) s = exp ((g.1 * s) • X g.2) * word X l s := by simp [word]

theorem word_append (X : γ → A) (l l' : List (ℝ × γ)) (s : ℝ) :
    word X (l ++ l') s = word X l s * word X l' s := by simp [word]

noncomputable def scale (a : ℝ) (l : List (ℝ × γ)) : List (ℝ × γ) := l.map fun g => (g.1 * a, g.2)

theorem word_scale (X : γ → A) (a : ℝ) (l : List (ℝ × γ)) (s : ℝ) :
    word X (scale a l) s = word X l (a * s) := by
  simp only [word, scale, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp, mul_assoc]

theorem exp_mul_exp_neg (X : A) (t : ℝ) : exp (t • X) * exp ((-t) • X) = 1 := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute]
  · rw [← add_smul, add_neg_cancel, zero_smul, exp_zero]
  · exact ((Commute.refl X).smul_left _).smul_right _

theorem word_reverse_mul (X : γ → A) (l : List (ℝ × γ)) (s : ℝ) :
    word X l.reverse s * word X l (-s) = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.reverse_cons, word_append, word_cons, word_cons, word_nil, mul_one]
    have : exp ((g.1 * s) • X g.2) * exp ((g.1 * -s) • X g.2) = 1 := by
      rw [mul_neg]; exact exp_mul_exp_neg _ _
    rw [mul_assoc, ← mul_assoc (exp _), this, one_mul, ih]

theorem Smooth.word (X : γ → A) (l : List (ℝ × γ)) : Smooth (Suz.word X l) := by
  induction l with
  | nil =>
    intro N
    refine ⟨fun n => if n = 0 then 1 else 0, ?_⟩
    cases N with
    | zero =>
      refine (Ord.const (1 : A)).congr fun s => ?_
      simp
    | succ N =>
      refine (Ord.zero (N+1)).congr fun s => ?_
      rw [Finset.sum_range_succ']
      simp
  | cons g l ih =>
    have h : Smooth (fun s : ℝ => NormedSpace.exp ((g.1 * s) • X g.2)) :=
      (Smooth.exp (X g.2)).comp_mul g.1
    have := h.mul ih
    have e : Suz.word X (g :: l) = fun s => NormedSpace.exp ((g.1 * s) • X g.2) * Suz.word X l s :=
      funext fun s => word_cons X g l s
    rw [e]; exact this

theorem word_ord_two (X : γ → A) (l : List (ℝ × γ)) :
    Ord 2 (fun s => word X l s - 1 - s • (l.map fun g => g.1 • X g.2).sum) := by
  induction l with
  | nil => refine (Ord.zero 2).congr fun s => ?_; simp
  | cons g l ih =>
    set Y := (l.map fun g => g.1 • X g.2).sum with hY
    have he : Ord 2 (fun s : ℝ => exp ((g.1 * s) • X g.2) - 1 - s • (g.1 • X g.2)) := by
      refine ((exp_ord_two (X g.2)).comp_mul g.1).congr fun s => ?_
      rw [smul_smul, mul_comm s]
    have he1 : Ord 1 (fun s : ℝ => exp ((g.1 * s) • X g.2) - 1) :=
      (exp_ord_one (X g.2)).comp_mul g.1
    have hw : Ord 1 (fun s => word X l s - 1) := by
      refine ((ih.mono (by omega : 1 ≤ 2)).add (Ord.pow_smul 1 Y)).congr fun s => ?_
      rw [pow_one]; abel
    have := (he.add ih).add (he1.mul hw)
    refine this.congr fun s => ?_
    rw [word_cons, List.map_cons, List.sum_cons, ← hY, smul_add]
    noncomm_ring

/-- `f = u + s^m e + O(s^{m+1})` with `u = 1 + O(s)`. -/
def Near (m : ℕ) (f u : ℝ → A) (e : A) : Prop :=
  Ord (m + 1) (fun s => f s - u s - s ^ m • e) ∧ Ord 1 (fun s => u s - 1)

theorem Near.bdd {m : ℕ} {f u : ℝ → A} {e : A} (h : Near m f u e) : Ord 0 u ∧ Ord 0 f := by
  have hu : Ord 0 u := by
    refine ((h.2.mono (Nat.zero_le _)).add (Ord.const (1:A))).congr fun s => ?_
    abel
  refine ⟨hu, ?_⟩
  refine (((h.1.mono (Nat.zero_le _)).add hu).add
    ((Ord.pow_smul m e).mono (Nat.zero_le _))).congr fun s => ?_
  abel

theorem Near.mul {m : ℕ} (hm : 1 ≤ m) {f g u v : ℝ → A} {e d : A} (h : Near m f u e)
    (h' : Near m g v d) : Near m (fun s => f s * g s) (fun s => u s * v s) (e + d) := by
  constructor
  · have t1 : Ord (m + 1) (fun s => (f s - u s - s ^ m • e) * g s) := h.1.mul_bdd h'.bdd.2
    have t2 : Ord (m + 1) (fun s => (u s + s ^ m • e) * (g s - v s - s ^ m • d)) :=
      Ord.bdd_mul (h.bdd.1.add ((Ord.pow_smul m e).mono (Nat.zero_le _))) h'.1
    have t3 : Ord (m + 1) (fun s => s ^ m • (e * (v s - 1) + (u s - 1) * d)) :=
      Ord.pow_smul_fun ((Ord.bdd_mul (Ord.const e) h'.2).add (h.2.mul_bdd (Ord.const d)))
    have t4 : Ord (m + 1) (fun s : ℝ => s ^ (m + m) • (e * d)) :=
      (Ord.pow_smul (m+m) (e*d)).mono (by omega)
    refine (((t1.add t2).add t3).add t4).congr fun s => ?_
    have e4 : s ^ (m + m) • (e * d) = (s ^ m • e) * (s ^ m • d) := by
      rw [smul_mul_smul_comm, pow_add]
    have e3 : s ^ m • (e * (v s - 1) + (u s - 1) * d)
        = (s ^ m • e) * v s - s ^ m • e + (u s * (s ^ m • d) - s ^ m • d) := by
      rw [smul_add, mul_sub, sub_mul, smul_sub, smul_sub, mul_one, one_mul, smul_mul_assoc,
        mul_smul_comm]
    rw [e3, e4, smul_add]
    generalize s ^ m • e = P
    generalize s ^ m • d = Q
    noncomm_ring
  · refine ((h.2.mul_bdd h'.bdd.1).add h'.2).congr fun s => ?_
    noncomm_ring

theorem sym_improve {m : ℕ} (hm : Even m) (hm1 : 1 ≤ m) (S : ℝ → A) (H : A)
    (hS : Smooth S) (hsym : ∀ s, S s * S (-s) = 1)
    (h : Ord m (fun s : ℝ => S s - exp (s • H))) :
    Ord (m + 1) (fun s : ℝ => S s - exp (s • H)) := by
  obtain ⟨E, hE⟩ := (hS.sub (Smooth.exp H)).leading h
  suffices E = 0 by
    refine hE.congr fun s => ?_
    rw [this, smul_zero, sub_zero]
  set U : ℝ → A := fun s => exp (s • H) with hU
  have hU1 : Ord 1 (fun s => U s - 1) := exp_ord_one H
  have hU1' : Ord 1 (fun s => U (-s) - 1) := by
    simpa using hU1.comp_mul (-1)
  set r : ℝ → A := fun s => S s - U s - s ^ m • E with hr
  have hr1 : Ord (m + 1) r := hE
  have hr2 : Ord (m + 1) (fun s => r (-s)) := by simpa using hr1.comp_mul (-1)
  have hSb : Ord 0 (fun s => S (-s)) := by simpa using hS.bdd.comp_mul (-1)
  have hUb : Ord 0 U := Ord.of_continuous (continuous_expc H)
  have t1 : Ord (m+1) (fun s => r s * S (-s)) := hr1.mul_bdd hSb
  have t2 : Ord (m+1) (fun s => (U s + s ^ m • E) * r (-s)) :=
    Ord.bdd_mul (hUb.add ((Ord.pow_smul m E).mono (Nat.zero_le _))) hr2
  have t3 : Ord (m+1) (fun s => s ^ m • (E * (U (-s) - 1) + (U s - 1) * E)) :=
    Ord.pow_smul_fun ((Ord.bdd_mul (Ord.const E) hU1').add (hU1.mul_bdd (Ord.const E)))
  have t4 : Ord (m+1) (fun s : ℝ => s ^ (m + m) • (E * E)) :=
    (Ord.pow_smul (m+m) (E*E)).mono (by omega)
  have total := ((t1.add t2).add t3).add t4
  have h2 : Ord (m+1) (fun s : ℝ => s ^ m • ((2:ℝ) • E)) := by
    refine total.neg.congr fun s => ?_
    have hpow : (-s) ^ m = s ^ m := hm.neg_pow s
    have hS1 : S s = U s + s ^ m • E + r s := by simp only [hr]; abel
    have hS2 : S (-s) = U (-s) + s ^ m • E + r (-s) := by simp only [hr, hpow]; abel
    have hUU : U s * U (-s) = 1 := exp_mul_exp_neg H s
    have e4 : s ^ (m + m) • (E * E) = (s ^ m • E) * (s ^ m • E) := by
      rw [smul_mul_smul_comm, pow_add]
    have e3 : s ^ m • (E * (U (-s) - 1) + (U s - 1) * E)
        = (s ^ m • E) * U (-s) - s ^ m • E + (U s * (s ^ m • E) - s ^ m • E) := by
      rw [smul_add, mul_sub, sub_mul, smul_sub, smul_sub, mul_one, one_mul, smul_mul_assoc,
        mul_smul_comm]
    have e2 : s ^ m • ((2:ℝ) • E) = s ^ m • E + s ^ m • E := by
      rw [two_smul, smul_add]
    have one := hsym s
    rw [e3, e4, e2]
    have expand : S s * S (-s) = r s * S (-s) + (U s + s ^ m • E) * r (-s)
        + (U s + s ^ m • E) * (U (-s) + s ^ m • E) := by
      rw [hS1, hS2]
      generalize s ^ m • E = P
      noncomm_ring
    rw [expand] at one
    have : r s * S (-s) + (U s + s ^ m • E) * r (-s)
        = 1 - (U s + s ^ m • E) * (U (-s) + s ^ m • E) := by
      rw [eq_sub_iff_add_eq]; exact one
    rw [this, ← hUU]
    generalize s ^ m • E = P
    noncomm_ring
  have := coeff_zero_of_ord h2
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-! ### The Suzuki stages -/

noncomputable def sCoeff (k : ℕ) : ℝ := (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1)))⁻¹

noncomputable def base (c : ℕ) : List (ℝ × Fin c) := List.ofFn fun j => ((1 / 2 : ℝ), j)

noncomputable def stages (c : ℕ) : ℕ → List (ℝ × Fin c)
  | 0 => base c ++ (base c).reverse
  | k + 1 =>
    scale (sCoeff (k + 2)) (stages c k) ++ scale (sCoeff (k + 2)) (stages c k)
      ++ scale (1 - 4 * sCoeff (k + 2)) (stages c k)
      ++ scale (sCoeff (k + 2)) (stages c k) ++ scale (sCoeff (k + 2)) (stages c k)

theorem stages_succ (c k : ℕ) : stages c (k+1) =
    scale (sCoeff (k+2)) (stages c k) ++ scale (sCoeff (k+2)) (stages c k)
      ++ scale (1 - 4 * sCoeff (k+2)) (stages c k)
      ++ scale (sCoeff (k+2)) (stages c k) ++ scale (sCoeff (k+2)) (stages c k) := rfl

theorem stages_reverse (c k : ℕ) : (stages c k).reverse = stages c k := by
  induction k with
  | zero => simp [stages]
  | succ k ih =>
    have h : ∀ a : ℝ, (scale a (stages c k)).reverse = scale a (stages c k) := by
      intro a
      rw [scale, ← List.map_reverse, ih]
    rw [stages_succ]
    simp only [List.reverse_append, h, List.append_assoc]

theorem coeff_eq (k : ℕ) :
    4 * sCoeff (k+2) ^ (2*k+3) + (1 - 4 * sCoeff (k+2)) ^ (2*k+3) = 0 := by
  set r : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (2 * ((k+2 : ℕ) : ℝ) - 1)) with hr
  have hexp : (1 : ℝ) / (2 * ((k+2 : ℕ) : ℝ) - 1) = ((2*k+3 : ℕ) : ℝ)⁻¹ := by
    rw [one_div]; congr 1; push_cast; ring
  have hrm : r ^ (2*k+3) = 4 := by
    rw [hr, hexp]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hr4 : r ≠ 4 := by
    intro h
    rw [h] at hrm
    have h2 : (4:ℝ) ^ 1 < 4 ^ (2*k+3) := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [hrm, pow_one] at h2
    exact lt_irrefl _ h2
  have h4 : 4 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr4)
  have ha : sCoeff (k+2) = (4 - r)⁻¹ := by rw [sCoeff, hr]
  have hb : 1 - 4 * sCoeff (k+2) = (-r) * sCoeff (k+2) := by
    rw [ha]; field_simp; ring
  have hodd : Odd (2*k+3) := ⟨k+1, by ring⟩
  rw [hb, mul_pow, hodd.neg_pow, hrm]
  ring

variable {c : ℕ}

theorem word_stages_succ (X : Fin c → A) (k : ℕ) (s : ℝ) :
    word X (stages c (k+1)) s =
      word X (stages c k) (sCoeff (k+2) * s) * word X (stages c k) (sCoeff (k+2) * s)
      * word X (stages c k) ((1 - 4 * sCoeff (k+2)) * s)
      * word X (stages c k) (sCoeff (k+2) * s) * word X (stages c k) (sCoeff (k+2) * s) := by
  rw [stages_succ]
  simp only [word_append, word_scale]

theorem word_sym (X : Fin c → A) (k : ℕ) (s : ℝ) :
    word X (stages c k) s * word X (stages c k) (-s) = 1 := by
  have := word_reverse_mul X (stages c k) s
  rwa [stages_reverse] at this

theorem near_scaled {m : ℕ} {f : ℝ → A} {H E : A}
    (h : Ord (m + 1) (fun s : ℝ => f s - exp (s • H) - s ^ m • E)) (a : ℝ) :
    Near m (fun s => f (a * s)) (fun s => exp ((a * s) • H)) (a ^ m • E) := by
  constructor
  · refine (h.comp_mul a).congr fun s => ?_
    rw [smul_smul (s ^ m), mul_pow, mul_comm (a ^ m)]
  · exact (exp_ord_one H).comp_mul a

theorem order (X : Fin c → A) (k : ℕ) :
    Ord (2*k+3) (fun s : ℝ => word X (stages c k) s - exp (s • ∑ j, X j)) := by
  set H := ∑ j, X j with hH
  induction k with
  | zero =>
    have hsum : (((stages c 0).map fun g => g.1 • X g.2)).sum = H := by
      have hb : ((base c).map fun g => g.1 • X g.2).sum = (1/2 : ℝ) • H := by
        rw [base, List.map_ofFn, List.sum_ofFn, hH, Finset.smul_sum]
        rfl
      simp only [stages, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, hb]
      rw [← add_smul]; norm_num
    have h2 : Ord 2 (fun s : ℝ => word X (stages c 0) s - exp (s • H)) := by
      refine ((word_ord_two X (stages c 0)).sub (exp_ord_two H)).congr fun s => ?_
      rw [hsum]; abel
    exact sym_improve (m := 2) even_two (by omega) _ H (Smooth.word X _) (word_sym X 0) h2
  | succ k ih =>
    obtain ⟨E, hE⟩ := ((Smooth.word X (stages c k)).sub (Smooth.exp H)).leading ih
    have hm1 : 1 ≤ 2*k+3 := by omega
    have na := near_scaled hE (sCoeff (k+2))
    have nb := near_scaled hE (1 - 4 * sCoeff (k+2))
    have total := (((na.mul hm1 na).mul hm1 nb).mul hm1 na).mul hm1 na
    have he : sCoeff (k+2) ^ (2*k+3) • E + sCoeff (k+2) ^ (2*k+3) • E
        + (1 - 4 * sCoeff (k+2)) ^ (2*k+3) • E + sCoeff (k+2) ^ (2*k+3) • E
        + sCoeff (k+2) ^ (2*k+3) • E = 0 := by
      have : sCoeff (k+2) ^ (2*k+3) + sCoeff (k+2) ^ (2*k+3)
          + (1 - 4 * sCoeff (k+2)) ^ (2*k+3) + sCoeff (k+2) ^ (2*k+3)
          + sCoeff (k+2) ^ (2*k+3) = 0 := by
        have := coeff_eq k
        linarith
      rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, this, zero_smul]
    have hU : ∀ s : ℝ, exp ((sCoeff (k+2) * s) • H) * exp ((sCoeff (k+2) * s) • H)
        * exp (((1 - 4 * sCoeff (k+2)) * s) • H)
        * exp ((sCoeff (k+2) * s) • H) * exp ((sCoeff (k+2) * s) • H) = exp (s • H) := by
      intro s
      letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      have add : ∀ x y : ℝ, exp (x • H) * exp (y • H) = exp ((x + y) • H) := by
        intro x y
        rw [add_smul, exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]
      rw [add, add, add, add]
      congr 2
      ring
    have h2 : Ord (2*k+3+1) (fun s : ℝ => word X (stages c (k+1)) s - exp (s • H)) := by
      refine total.1.congr fun s => ?_
      dsimp only
      rw [word_stages_succ, hU, he, smul_zero, sub_zero]
    have := sym_improve (m := 2*k+3+1) ⟨k+2, by omega⟩ (by omega) _ H (Smooth.word X _)
      (word_sym X (k+1)) h2
    have e : 2 * (k+1) + 3 = 2*k+3+1+1 := by omega
    rw [e]; exact this

/-! ### The error generator -/

variable {γ' : Type*}

noncomputable def conj (X : γ' → A) (s : ℝ) : List (ℝ × γ') → A → A
  | [], B => B
  | g :: l, B => conj X s l (exp ((-(g.1 * s)) • X g.2) * B * exp ((g.1 * s) • X g.2))

theorem star_exp_skew {x : A} (hx : star x = -x) (t : ℝ) :
    star (exp (t • x)) = exp ((-t) • x) := by
  rw [star_exp, star_smul, star_trivial, hx, smul_neg, neg_smul]

theorem conj_eq (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (s : ℝ) (l : List (ℝ × γ')) (B : A) :
    conj X s l B = star (word X l s) * B * word X l s := by
  induction l generalizing B with
  | nil => simp [conj]
  | cons g l ih =>
    rw [conj, ih, word_cons, star_mul, star_exp_skew (hX _)]
    simp only [mul_assoc]

theorem word_unitary (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (s : ℝ) :
    word X l s ∈ unitary A := by
  induction l with
  | nil => simp [one_mem]
  | cons g l ih =>
    rw [word_cons]
    refine mul_mem ?_ ih
    rw [Unitary.mem_iff, star_exp_skew (hX _)]
    constructor
    · have := exp_mul_exp_neg (X g.2) (-(g.1 * s))
      rwa [neg_neg] at this
    · exact exp_mul_exp_neg _ _

theorem norm_conj (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (s : ℝ) (B : A) :
    ‖conj X s l B‖ = ‖B‖ := by
  rw [conj_eq X hX]
  have h := word_unitary X hX l s
  rw [CStarRing.norm_mul_mem_unitary _ h,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h)]

theorem conj_sum (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (s : ℝ)
    {ι : Type*} (t : Finset ι) (f : ι → A) :
    conj X s l (∑ i ∈ t, f i) = ∑ i ∈ t, conj X s l (f i) := by
  simp only [conj_eq X hX, Finset.mul_sum, Finset.sum_mul]

theorem conj_add (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (s : ℝ)
    (B C : A) : conj X s l (B + C) = conj X s l B + conj X s l C := by
  simp only [conj_eq X hX, mul_add, add_mul]

theorem conj_smul (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (s : ℝ)
    (r : ℝ) (B : A) : conj X s l (r • B) = r • conj X s l B := by
  simp only [conj_eq X hX, mul_smul_comm, smul_mul_assoc]

noncomputable def ad (X : γ' → A) (g : ℝ × γ') (B : A) : A := g.1 • (B * X g.2 - X g.2 * B)

theorem single_taylor (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (g : ℝ × γ') (M : ℕ) (B : A)
    (s : ℝ) :
    ‖exp ((-(g.1 * s)) • X g.2) * B * exp ((g.1 * s) • X g.2)
      - ∑ m ∈ Finset.range M, s ^ m • ((m ! : ℝ)⁻¹ • (ad X g)^[m] B)‖
      ≤ ‖(ad X g)^[M] B‖ * |s| ^ M := by
  have hder : ∀ (B : A) (t : ℝ), HasDerivAt
      (fun t : ℝ => exp ((-(g.1 * t)) • X g.2) * B * exp ((g.1 * t) • X g.2))
      (exp ((-(g.1 * t)) • X g.2) * ad X g B * exp ((g.1 * t) • X g.2)) t := by
    intro B t
    have h1 : HasDerivAt (fun t : ℝ => exp ((-(g.1 * t)) • X g.2))
        ((-g.1) • (exp ((-(g.1 * t)) • X g.2) * X g.2)) t := by
      have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (X g.2) (-g.1 * t)).scomp t
        ((hasDerivAt_id t).const_mul (-g.1))
      simpa [neg_mul, Function.comp_def] using this
    have h2 : HasDerivAt (fun t : ℝ => exp ((g.1 * t) • X g.2))
        (g.1 • (X g.2 * exp ((g.1 * t) • X g.2))) t := by
      have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (X g.2) (g.1 * t)).scomp t
        ((hasDerivAt_id t).const_mul g.1)
      simpa [Function.comp_def] using this
    refine ((h1.mul_const B).mul h2).congr_deriv ?_
    simp only [ad, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, smul_sub, mul_sub, sub_mul,
      mul_assoc]
    abel
  induction M generalizing B s with
  | zero =>
    have := norm_conj X hX [g] s B
    simp only [conj] at this
    simpa [neg_smul] using this.le
  | succ M ih =>
    set F : ℝ → A := fun t => exp ((-(g.1 * t)) • X g.2) * B * exp ((g.1 * t) • X g.2)
      - ∑ m ∈ Finset.range (M+1), t ^ m • ((m ! : ℝ)⁻¹ • (ad X g)^[m] B) with hF
    have hF' : ∀ t, HasDerivAt F
        (exp ((-(g.1 * t)) • X g.2) * ad X g B * exp ((g.1 * t) • X g.2)
        - ∑ m ∈ Finset.range M, t ^ m • ((m ! : ℝ)⁻¹ • (ad X g)^[m] (ad X g B))) t := by
      intro t
      refine (hder B t).sub ?_
      exact (hasDerivAt_taylor M (fun m => (ad X g)^[m] B) t)
    have F0 : F 0 = 0 := by
      simp [hF, Finset.sum_range_succ', exp_zero]
    have := norm_le_of_deriv hF' F0 s (‖(ad X g)^[M] (ad X g B)‖ * |s| ^ M) (fun t ht => by
      refine (ih (ad X g B) t).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (norm_nonneg _))
    rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply]
    exact this

noncomputable def Gam (X : γ' → A) : List (ℝ × γ') → ℕ → A → ℝ
  | [], M, B => if M = 0 then ‖B‖ else 0
  | g :: l, M, B =>
    (∑ m ∈ Finset.range M, (m ! : ℝ)⁻¹ * Gam X l (M - m) ((ad X g)^[m] B)) + ‖(ad X g)^[M] B‖

theorem conj_taylor (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ')) (M : ℕ) (B : A) :
    ∃ T : ℕ → A, ∀ s : ℝ, ‖conj X s l B - ∑ j ∈ Finset.range M, s ^ j • T j‖
      ≤ |s| ^ M * Gam X l M B := by
  induction l generalizing M B with
  | nil =>
    refine ⟨fun j => if j = 0 then B else 0, fun s => ?_⟩
    cases M with
    | zero => simp [conj, Gam]
    | succ M =>
      simp [conj, Gam, Finset.sum_range_succ']
  | cons g l ih =>
    choose T hT using fun m => ih (M - m) ((ad X g)^[m] B)
    refine ⟨fun j => ∑ m ∈ Finset.range M,
      if m ≤ j then (m ! : ℝ)⁻¹ • T m (j - m) else 0, fun s => ?_⟩
    have hre : ∑ j ∈ Finset.range M, s ^ j • (∑ m ∈ Finset.range M,
          if m ≤ j then (m ! : ℝ)⁻¹ • T m (j - m) else 0)
        = ∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) •
            ∑ i ∈ Finset.range (M - m), s ^ i • T m i := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < M := Finset.mem_range.mp hm
      have hsplit := Finset.sum_range_add
        (fun j => s ^ j • (if m ≤ j then (m ! : ℝ)⁻¹ • T m (j - m) else 0)) m (M - m)
      rw [Nat.add_sub_cancel' hm'.le] at hsplit
      rw [hsplit, Finset.sum_eq_zero, zero_add]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, smul_smul, smul_smul, pow_add]
        congr 1; ring
      · intro j hj
        rw [if_neg (by have := Finset.mem_range.mp hj; omega), smul_zero]
    set r : A := exp ((-(g.1 * s)) • X g.2) * B * exp ((g.1 * s) • X g.2)
      - ∑ m ∈ Finset.range M, s ^ m • ((m ! : ℝ)⁻¹ • (ad X g)^[m] B) with hr
    have hsplit : conj X s (g :: l) B
        = (∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) • conj X s l ((ad X g)^[m] B))
          + conj X s l r := by
      have : exp ((-(g.1 * s)) • X g.2) * B * exp ((g.1 * s) • X g.2)
          = (∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) • (ad X g)^[m] B) + r := by
        simp only [hr, smul_smul]; abel
      rw [conj, this, conj_add X hX, conj_sum X hX]
      simp only [conj_smul X hX]
    rw [hre, hsplit]
    have hrw : (∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) • conj X s l ((ad X g)^[m] B))
          + conj X s l r - ∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) •
            ∑ i ∈ Finset.range (M - m), s ^ i • T m i
        = (∑ m ∈ Finset.range M, (s ^ m * (m ! : ℝ)⁻¹) • (conj X s l ((ad X g)^[m] B)
            - ∑ i ∈ Finset.range (M - m), s ^ i • T m i)) + conj X s l r := by
      simp only [smul_sub, Finset.sum_sub_distrib]; abel
    rw [hrw, Gam, mul_add, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm' : m < M := Finset.mem_range.mp hm
      rw [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (m ! : ℝ)⁻¹)]
      calc |s| ^ m * (m ! : ℝ)⁻¹ * ‖conj X s l ((ad X g)^[m] B)
              - ∑ i ∈ Finset.range (M - m), s ^ i • T m i‖
          ≤ |s| ^ m * (m ! : ℝ)⁻¹ * (|s| ^ (M - m) * Gam X l (M - m) ((ad X g)^[m] B)) :=
            mul_le_mul_of_nonneg_left (hT m s) (by positivity)
        _ = (|s| ^ m * |s| ^ (M - m)) * ((m ! : ℝ)⁻¹ * Gam X l (M - m) ((ad X g)^[m] B)) := by
            ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hm'.le]
    · rw [norm_conj X hX, mul_comm]
      exact single_taylor X hX g M B s

def nest (X : γ' → A) (w : List γ') (B : A) : A := w.foldl (fun B g => B * X g - X g * B) B

theorem nest_append (X : γ' → A) (w w' : List γ') (B : A) :
    nest X (w ++ w') B = nest X w' (nest X w B) := by simp [nest, List.foldl_append]

theorem ad_smul_nest (X : γ' → A) (g : ℝ × γ') (d : ℝ) (w : List γ') (B0 : A) (m : ℕ) :
    (ad X g)^[m] (d • nest X w B0)
      = (d * g.1 ^ m) • nest X (w ++ List.replicate m g.2) B0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ', ← List.append_assoc,
      nest_append X (w ++ List.replicate m g.2) [g.2]]
    generalize nest X (w ++ List.replicate m g.2) B0 = P
    simp only [nest, List.foldl_cons, List.foldl_nil, ad, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, smul_smul]
    congr 1; ring

def Kc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, M => (∑ m ∈ Finset.range M, Kc n (M - m)) + 1

theorem Gam_bound (X : γ' → A) (B0 : A) (Θ β : ℝ) (hΘ : 1 ≤ Θ) (hβ : 0 ≤ β)
    (l : List (ℝ × γ')) (hl : ∀ g ∈ l, |g.1| ≤ Θ) (M : ℕ) (d : ℝ) (w : List γ')
    (h : ∀ w' : List γ', w'.length = w.length + M → ‖nest X w' B0‖ ≤ β) :
    Gam X l M (d • nest X w B0) ≤ |d| * Θ ^ M * (Kc l.length M) * β := by
  induction l generalizing M d w with
  | nil =>
    simp only [Gam, List.length_nil, Kc, Nat.cast_one, mul_one]
    split
    · rename_i hM
      subst hM
      rw [norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (h w (by simp)) (abs_nonneg _)
    · have : 0 ≤ Θ := by linarith
      positivity
  | cons g l ih =>
    have hΘ0 : 0 ≤ Θ := by linarith
    have hg : |g.1| ≤ Θ := hl g (List.mem_cons_self ..)
    have key : ∀ m : ℕ, |d * g.1 ^ m| ≤ |d| * Θ ^ m := by
      intro m
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg _) (abs_nonneg _)
    have hlen : (Kc (g :: l).length M : ℝ)
        = (∑ m ∈ Finset.range M, (Kc l.length (M - m) : ℝ)) + 1 := by
      simp [Kc]
    have e : |d| * Θ ^ M * (Kc (g :: l).length M) * β
        = (∑ m ∈ Finset.range M, |d| * Θ ^ M * (Kc l.length (M - m)) * β) + |d| * Θ ^ M * β := by
      rw [hlen, mul_add, add_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
    rw [e, Gam]
    refine add_le_add (Finset.sum_le_sum fun m hm => ?_) ?_
    · have hm' : m < M := Finset.mem_range.mp hm
      rw [ad_smul_nest]
      have hi := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) (M - m) (d * g.1 ^ m)
        (w ++ List.replicate m g.2) (fun w' hw' => h w' (by
          rw [hw', List.length_append, List.length_replicate]; omega))
      have h1 : (m ! : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero)
      have hnn : 0 ≤ |d * g.1 ^ m| * Θ ^ (M - m) * (Kc l.length (M - m)) * β := by positivity
      calc (m ! : ℝ)⁻¹ * Gam X l (M - m) ((d * g.1 ^ m) • nest X (w ++ List.replicate m g.2) B0)
          ≤ (m ! : ℝ)⁻¹ * (|d * g.1 ^ m| * Θ ^ (M - m) * (Kc l.length (M - m)) * β) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ ≤ |d * g.1 ^ m| * Θ ^ (M - m) * (Kc l.length (M - m)) * β :=
            mul_le_of_le_one_left hnn h1
        _ ≤ (|d| * Θ ^ m) * Θ ^ (M - m) * (Kc l.length (M - m)) * β := by
            have := key m
            gcongr
        _ = |d| * Θ ^ M * (Kc l.length (M - m)) * β := by
            have : Θ ^ m * Θ ^ (M - m) = Θ ^ M := by
              rw [← pow_add, Nat.add_sub_cancel' hm'.le]
            rw [← this]; ring
    · rw [ad_smul_nest, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (key M) (h _ (by simp)) (norm_nonneg _) (by positivity)

def gen : List (ℝ × γ') → List (ℝ × List (ℝ × γ') × γ')
  | [] => []
  | g :: l => (g.1, l, g.2) :: gen l

noncomputable def terms [Fintype γ'] (l : List (ℝ × γ')) : List (ℝ × List (ℝ × γ') × γ') :=
  (Finset.univ.toList.map fun c => ((1 : ℝ), l, c)) ++ (gen l).map fun t => (-t.1, t.2.1, t.2.2)

noncomputable def Mgen [Fintype γ'] (X : γ' → A) (l : List (ℝ × γ')) (s : ℝ) : A :=
  ((terms l).map fun t => t.1 • conj X s t.2.1 (X t.2.2)).sum

theorem hasDerivAt_star_word (X : γ' → A) (hX : ∀ g, star (X g) = -X g) (l : List (ℝ × γ'))
    (s : ℝ) : HasDerivAt (fun t => star (word X l t))
      (-(((gen l).map fun t => t.1 • conj X s t.2.1 (X t.2.2)).sum) * star (word X l s)) s := by
  induction l with
  | nil => simpa [gen] using hasDerivAt_const s (1 : A)
  | cons g l ih =>
    have h1 : HasDerivAt (fun t : ℝ => exp ((-(g.1 * t)) • X g.2))
        ((-g.1) • (X g.2 * exp ((-(g.1 * s)) • X g.2))) s := by
      have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (X g.2) (-g.1 * s)).scomp s
        ((hasDerivAt_id s).const_mul (-g.1))
      simpa [neg_mul, Function.comp_def] using this
    have hf : (fun t => star (word X (g :: l) t))
        = fun t => star (word X l t) * exp ((-(g.1 * t)) • X g.2) := by
      funext t
      rw [word_cons, star_mul, star_exp_skew (hX _)]
    have hval := congrFun hf s
    rw [hf]
    refine (ih.mul h1).congr_deriv ?_
    have hu := word_unitary X hX l s
    have hww : word X l s * star (word X l s) = 1 := (Unitary.mem_iff.mp hu).2
    simp only [gen, List.map_cons, List.sum_cons]
    rw [hval, conj_eq X hX s l (X g.2)]
    generalize ((gen l).map fun t => t.1 • conj X s t.2.1 (X t.2.2)).sum = Q
    generalize word X l s = W at hww ⊢
    generalize exp ((-(g.1 * s)) • X g.2) = e
    have key : star W * X g.2 * W * (star W * e) = star W * (X g.2 * e) := by
      calc star W * X g.2 * W * (star W * e) = star W * X g.2 * (W * star W) * e := by
            simp only [mul_assoc]
        _ = _ := by rw [hww, mul_one, mul_assoc]
    have e1 : -(g.1 • (star W * X g.2 * W) + Q) * (star W * e)
        = -(g.1 • (star W * (X g.2 * e))) + -(Q * star W * e) := by
      rw [neg_mul, add_mul, smul_mul_assoc, key, neg_add, mul_assoc]
    have e2 : star W * -g.1 • (X g.2 * e) = -(g.1 • (star W * (X g.2 * e))) := by
      rw [neg_smul, mul_neg, mul_smul_comm]
    rw [e1, e2, neg_mul, neg_mul]
    abel

theorem hasDerivAt_err [Fintype γ'] (X : γ' → A) (hX : ∀ g, star (X g) = -X g)
    (l : List (ℝ × γ')) (s : ℝ) :
    HasDerivAt (fun t : ℝ => star (word X l t) * exp (t • ∑ c, X c))
      (Mgen X l s * (star (word X l s) * exp (s • ∑ c, X c))) s := by
  set H := ∑ c, X c with hH
  refine ((hasDerivAt_star_word X hX l s).mul (hasDerivAt_expc H s)).congr_deriv ?_
  have hu := word_unitary X hX l s
  have hww : word X l s * star (word X l s) = 1 := (Unitary.mem_iff.mp hu).2
  have hM : Mgen X l s = conj X s l H
      - ((gen l).map fun t => t.1 • conj X s t.2.1 (X t.2.2)).sum := by
    rw [Mgen, terms, List.map_append, List.sum_append, List.map_map, hH, conj_sum X hX,
      sub_eq_add_neg]
    congr 1
    · rw [← Finset.sum_map_toList]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp
    · rw [List.sum_neg, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp
  rw [hM, conj_eq X hX s l H]
  generalize ((gen l).map fun t => t.1 • conj X s t.2.1 (X t.2.2)).sum = Q
  generalize word X l s = W at hww ⊢
  generalize exp (s • H) = e
  have key : star W * H * W * (star W * e) = star W * (H * e) := by
    calc star W * H * W * (star W * e) = star W * H * (W * star W) * e := by
          simp only [mul_assoc]
      _ = _ := by rw [hww, mul_one, mul_assoc]
  rw [sub_mul, key, neg_mul, neg_mul, mul_assoc]
  abel

/-! ### Main estimate -/

noncomputable def Theta (l : List (ℝ × γ')) : ℝ := 1 + (l.map fun g => |g.1|).sum

theorem one_le_Theta (l : List (ℝ × γ')) : 1 ≤ Theta l := by
  have : 0 ≤ (l.map fun g => |g.1|).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  unfold Theta; linarith

theorem abs_le_Theta (l : List (ℝ × γ')) (g : ℝ × γ') (hg : g ∈ l) : |g.1| ≤ Theta l := by
  have : |g.1| ≤ (l.map fun g => |g.1|).sum := List.single_le_sum (by
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _) _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  unfold Theta; linarith

theorem gen_spec (l : List (ℝ × γ')) (t : ℝ × List (ℝ × γ') × γ') (ht : t ∈ gen l) :
    (∃ g ∈ l, g.1 = t.1 ∧ g.2 = t.2.2) ∧ t.2.1 <:+ l := by
  induction l with
  | nil => simp [gen] at ht
  | cons g l ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨⟨g, List.mem_cons_self .., rfl, rfl⟩, List.suffix_cons _ _⟩
    · obtain ⟨⟨g', hg', h'⟩, hs⟩ := ih h
      exact ⟨⟨g', List.mem_cons_of_mem _ hg', h'⟩, hs.trans (List.suffix_cons _ _)⟩

theorem terms_spec [Fintype γ'] (l : List (ℝ × γ')) (t : ℝ × List (ℝ × γ') × γ')
    (ht : t ∈ terms l) : |t.1| ≤ Theta l ∧ t.2.1 <:+ l := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    exact ⟨by simpa using one_le_Theta l, List.suffix_refl _⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨g, hg, h1, _⟩, hs⟩ := gen_spec l u hu
    refine ⟨?_, hs⟩
    rw [abs_neg, ← h1]
    exact abs_le_Theta l g hg

noncomputable def Cst [Fintype γ'] (l : List (ℝ × γ')) (p : ℕ) : ℝ :=
  ((terms l).map fun t => |t.1| * Theta l ^ p * (Kc t.2.1.length p)).sum

theorem Cst_nonneg [Fintype γ'] (l : List (ℝ × γ')) (p : ℕ) : 0 ≤ Cst l p := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  have := le_trans zero_le_one (one_le_Theta l)
  positivity

theorem list_taylor {ι : Type*} (L : List ι) (f : ι → ℝ → A) (b : ι → ℝ) (p : ℕ)
    (h : ∀ i ∈ L, ∃ T : ℕ → A, ∀ s : ℝ, ‖f i s - ∑ j ∈ Finset.range p, s ^ j • T j‖
      ≤ |s| ^ p * b i) :
    ∃ T : ℕ → A, ∀ s : ℝ, ‖(L.map fun i => f i s).sum - ∑ j ∈ Finset.range p, s ^ j • T j‖
      ≤ |s| ^ p * (L.map b).sum := by
  induction L with
  | nil => exact ⟨0, fun s => by simp⟩
  | cons i L ih =>
    obtain ⟨T1, h1⟩ := h i (List.mem_cons_self ..)
    obtain ⟨T2, h2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨T1 + T2, fun s => ?_⟩
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      mul_add]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h1 s) (h2 s))

theorem main_est [Fintype γ'] (X : γ' → A) (hX : ∀ g, star (X g) = -X g)
    (l : List (ℝ × γ')) (p : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hnest : ∀ (c0 : γ') (w : List γ'), w.length = p → ‖nest X w (X c0)‖ ≤ β)
    (hord : Ord (p+1) (fun s : ℝ => word X l s - exp (s • ∑ c, X c))) :
    (∀ s : ℝ, ‖Mgen X l s‖ ≤ Cst l p * β * |s| ^ p) ∧
    (∀ s : ℝ, ‖word X l s - exp (s • ∑ c, X c)‖ ≤ Cst l p * β * |s| ^ (p+1)) := by
  set H := ∑ c, X c with hH
  obtain ⟨Q, hQ⟩ : ∃ T : ℕ → A, ∀ s : ℝ, ‖Mgen X l s - ∑ j ∈ Finset.range p, s ^ j • T j‖
      ≤ |s| ^ p * (Cst l p * β) := by
    have hb : ((terms l).map fun t => |t.1| * Theta l ^ p * (Kc t.2.1.length p) * β).sum
        = Cst l p * β := by
      rw [Cst, ← List.sum_map_mul_right]
    rw [← hb]
    refine list_taylor (terms l) (fun t s => t.1 • conj X s t.2.1 (X t.2.2))
      (fun t => |t.1| * Theta l ^ p * (Kc t.2.1.length p) * β) p fun t ht => ?_
    obtain ⟨_, hs⟩ := terms_spec l t ht
    obtain ⟨T, hT⟩ := conj_taylor X hX t.2.1 p (X t.2.2)
    refine ⟨fun j => t.1 • T j, fun s => ?_⟩
    have e : t.1 • conj X s t.2.1 (X t.2.2) - ∑ j ∈ Finset.range p, s ^ j • t.1 • T j
        = t.1 • (conj X s t.2.1 (X t.2.2) - ∑ j ∈ Finset.range p, s ^ j • T j) := by
      rw [smul_sub, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [e, norm_smul, Real.norm_eq_abs]
    have hG := Gam_bound X (X t.2.2) (Theta l) β (one_le_Theta l) hβ t.2.1
      (fun g hg => abs_le_Theta l g (hs.subset hg)) p 1 []
      (fun w' hw' => hnest _ _ (by simpa using hw'))
    simp only [one_smul, abs_one, one_mul] at hG
    have hG' : Gam X t.2.1 p (X t.2.2) ≤ Theta l ^ p * (Kc t.2.1.length p) * β := by
      simpa [nest] using hG
    calc |t.1| * ‖conj X s t.2.1 (X t.2.2) - ∑ j ∈ Finset.range p, s ^ j • T j‖
        ≤ |t.1| * (|s| ^ p * (Theta l ^ p * (Kc t.2.1.length p) * β)) :=
          mul_le_mul_of_nonneg_left ((hT s).trans
            (mul_le_mul_of_nonneg_left hG' (by positivity))) (abs_nonneg _)
      _ = _ := by ring
  have hu := word_unitary X hX l
  set E : ℝ → A := fun t => star (word X l t) * exp (t • H) with hE
  have hE' : ∀ s, HasDerivAt E (Mgen X l s * E s) s := fun s => hasDerivAt_err X hX l s
  have hE1 : ∀ s, E s - 1 = star (word X l s) * (exp (s • H) - word X l s) := by
    intro s
    rw [mul_sub, (Unitary.mem_iff.mp (hu s)).1]
  have hEord : Ord (p+1) (fun s => E s - 1) := by
    have hb : Ord 0 (fun s => star (word X l s)) := by
      intro R
      refine ⟨1, fun s _ => ?_⟩
      rw [pow_zero, mul_one]
      change ‖star (word X l s)‖ ≤ 1
      rcases subsingleton_or_nontrivial A with h | h
      · rw [Subsingleton.elim (star (word X l s)) 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_of_mem_unitary (Unitary.star_mem (hu s))).le
    have := Ord.bdd_mul hb hord.neg
    refine this.congr fun s => ?_
    rw [hE1, neg_sub]
  have hEb : Ord 0 E := by
    refine ((hEord.mono (Nat.zero_le _)).add (Ord.const (1:A))).congr fun s => ?_
    abel
  have hMQ : Ord p (fun s => Mgen X l s - ∑ j ∈ Finset.range p, s ^ j • Q j) := by
    intro R
    exact ⟨Cst l p * β, fun s _ => (hQ s).trans (le_of_eq (by ring))⟩
  have hQ0 : ∀ k ≤ p, ∀ j < k, Q j = 0 := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      have hlt := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hlt j h
      have hrest : Ord (j+1) (fun s : ℝ => Mgen X l s - s ^ j • Q j) := by
        have hsum : Ord (j+1) (fun s : ℝ =>
            ∑ i ∈ (Finset.range p).erase j, s ^ i • Q i) := by
          refine Ord.sum _ fun i hi => ?_
          rw [Finset.mem_erase] at hi
          by_cases h : i < j
          · refine (Ord.zero (j+1)).congr fun s => ?_
            rw [hlt i h, smul_zero]
          · exact (Ord.pow_smul i (Q i)).mono (by omega)
        refine ((hMQ.mono (by omega : j+1 ≤ p)).add hsum).congr fun s => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : j < p))]
        abel
      set D : A := ((j : ℝ) + 1)⁻¹ • Q j with hD
      have hg' : ∀ s : ℝ, HasDerivAt (fun t : ℝ => E t - 1 - t ^ (j+1) • D)
          (Mgen X l s * E s - s ^ j • Q j) s := by
        intro s
        have h2 : HasDerivAt (fun t : ℝ => t ^ (j+1) • D) (s ^ j • Q j) s := by
          refine ((hasDerivAt_pow (j+1) s).smul_const D).congr_deriv ?_
          rw [hD, smul_smul]
          congr 1
          have : ((j : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp
        exact ((hE' s).sub_const 1).sub h2
      have hgord : Ord (j+1) (fun s : ℝ => Mgen X l s * E s - s ^ j • Q j) := by
        have h1 := hrest.mul_bdd hEb
        have h2 : Ord (j+1) (fun s : ℝ => (s ^ j • Q j) * (E s - 1)) :=
          (Ord.pow_smul j (Q j)).mul (hEord.mono (by omega : 1 ≤ p+1))
        refine (h1.add h2).congr fun s => ?_
        rw [sub_mul, mul_sub, mul_one]
        abel
      have hg := Ord.of_deriv hg' (by simp [hE, exp_zero, (Unitary.mem_iff.mp (hu 0)).1,
        show word X l 0 = 1 by
          unfold word
          refine List.prod_eq_one fun x hx => ?_
          obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
          simp [exp_zero]]) hgord
      have hDord : Ord (j+1+1) (fun s : ℝ => s ^ (j+1) • D) := by
        refine ((hEord.mono (by omega : j+1+1 ≤ p+1)).sub hg).congr fun s => ?_
        abel
      have := coeff_zero_of_ord hDord
      exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero (by positivity))
  have hMb : ∀ s : ℝ, ‖Mgen X l s‖ ≤ Cst l p * β * |s| ^ p := by
    intro s
    have h := hQ s
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [hQ0 p le_rfl j (Finset.mem_range.mp hj), smul_zero]), sub_zero] at h
    exact h.trans (le_of_eq (by ring))
  refine ⟨hMb, fun s => ?_⟩
  have hn : ‖word X l s - exp (s • H)‖ = ‖E s - 1‖ := by
    rw [hE1, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s)), norm_sub_rev]
  rw [hn, pow_succ, ← mul_assoc]
  have hE0 : E 0 - 1 = 0 := by
    have : word X l 0 = 1 := by
      unfold word
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      simp [exp_zero]
    simp [hE, this, exp_zero]
  refine norm_le_of_deriv (g := fun t => E t - 1) (fun t => (hE' t).sub_const 1) hE0 s _
    fun t ht => ?_
  have hEn : ‖Mgen X l t * E t‖ = ‖Mgen X l t‖ := by
    refine CStarRing.norm_mul_mem_unitary _ ?_
    refine mul_mem (Unitary.star_mem (hu t)) ?_
    have := word_unitary (fun _ : Unit => H) (fun _ => by
      rw [hH, star_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => hX c) [((1:ℝ), ())] t
    simpa [word] using this
  rw [hEn]
  refine (hMb t).trans ?_
  have : 0 ≤ Cst l p * β := mul_nonneg (Cst_nonneg l p) hβ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) this

end OptLocalHamSim.Dev.Suz
end

section
open scoped Matrix Matrix.Norms.L2Operator
open NormedSpace

namespace OptLocalHamSim.Dev.Suz

/-! ### Pauli strings -/

def pmul : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

noncomputable def ph : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

theorem pauliMat_mul (a b : Fin 4) : pauliMat a * pauliMat b = ph a b • pauliMat (pmul a b) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_bool]
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;> simp [pauliMat, pmul, ph]

theorem pmul_comm (a b : Fin 4) : pmul a b = pmul b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem ph_swap (a b : Fin 4) : ph b a = ph a b ∨ ph b a = - ph a b := by
  fin_cases a <;> fin_cases b <;> simp [ph]

theorem norm_ph (a b : Fin 4) : ‖ph a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [ph]

theorem ph_zero_left (a : Fin 4) : ph 0 a = 1 := by fin_cases a <;> rfl
theorem ph_zero_right (a : Fin 4) : ph a 0 = 1 := by fin_cases a <;> rfl
theorem pmul_zero_left (a : Fin 4) : pmul 0 a = a := by fin_cases a <;> rfl
theorem ph_self (a : Fin 4) : ph a a = 1 := by fin_cases a <;> rfl
theorem pmul_self (a : Fin 4) : pmul a a = 0 := by fin_cases a <;> rfl

theorem pauliMat_conj (a : Fin 4) (x y : Bool) : star (pauliMat a x y) = pauliMat a y x := by
  fin_cases a <;> cases x <;> cases y <;> simp [pauliMat]

theorem pauliMat_complete (x y z w : Bool) :
    ∑ k : Fin 4, pauliMat k x y * pauliMat k z w
      = if x = w ∧ y = z then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases x <;> cases y <;> cases z <;> cases w <;> simp [pauliMat] <;> norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ps_mul (σ τ : ι → Fin 4) :
    pauliString σ * pauliString τ
      = (∏ i, ph (σ i) (τ i)) • pauliString (fun i => pmul (σ i) (τ i)) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (σ i) (x i) b * pauliMat (τ i) b (y i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := congrFun (congrFun (pauliMat_mul (σ i) (τ i)) (x i)) (y i)
  simpa [Matrix.mul_apply] using this

theorem ps_zero : pauliString (fun _ : ι => (0 : Fin 4)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.of_apply, pauliMat, if_true, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem ps_sq (σ : ι → Fin 4) : pauliString σ * pauliString σ = 1 := by
  rw [ps_mul]
  simp only [ph_self, pmul_self, Finset.prod_const_one, one_smul, ps_zero]

theorem ps_herm (σ : ι → Fin 4) : (pauliString σ)ᴴ = pauliString σ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString, Matrix.of_apply, star_prod, pauliMat_conj]

theorem ps_comm_or_anti (σ τ : ι → Fin 4) :
    pauliString σ * pauliString τ = pauliString τ * pauliString σ ∨
    pauliString τ * pauliString σ = -(pauliString σ * pauliString τ) := by
  have key : (∏ i, ph (τ i) (σ i)) = (∏ i, ph (σ i) (τ i)) ∨
      (∏ i, ph (τ i) (σ i)) = -(∏ i, ph (σ i) (τ i)) := by
    refine Finset.induction_on (Finset.univ : Finset ι) (Or.inl rfl) fun a s ha ih => ?_
    simp only [Finset.prod_insert ha]
    rcases ph_swap (σ a) (τ a) with h1 | h1 <;> rcases ih with h2 | h2 <;>
      simp only [h1, h2, mul_neg, neg_mul, neg_neg, true_or, or_true]
  have e : (fun i => pmul (τ i) (σ i)) = fun i => pmul (σ i) (τ i) :=
    funext fun i => pmul_comm _ _
  rcases key with h | h
  · left
    rw [ps_mul, ps_mul, e, h]
  · right
    rw [ps_mul, ps_mul, e, h, neg_smul]

theorem ps_comm_of_disjoint (σ τ : ι → Fin 4) (h : ∀ i, σ i = 0 ∨ τ i = 0) :
    pauliString σ * pauliString τ = pauliString τ * pauliString σ := by
  have e : (fun i => pmul (τ i) (σ i)) = fun i => pmul (σ i) (τ i) :=
    funext fun i => pmul_comm _ _
  have e2 : (∏ i, ph (τ i) (σ i)) = ∏ i, ph (σ i) (τ i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases h i with h | h <;> rw [h, ph_zero_left, ph_zero_right]
  rw [ps_mul, ps_mul, e, e2]

theorem ps_complete (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ∑ σ : ι → Fin 4, Matrix.trace (pauliString σ * A) • pauliString σ
      = (2 : ℂ) ^ Fintype.card ι • A := by
  ext z w
  have key : ∀ x y : ι → Bool, ∑ σ : ι → Fin 4, pauliString σ x y * pauliString σ z w
      = if x = w ∧ y = z then (2 : ℂ) ^ Fintype.card ι else 0 := by
    intro x y
    simp only [pauliString, Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i k => pauliMat k (x i) (y i) * pauliMat k (z i) (w i))]
    simp only [pauliMat_complete]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rename_i h
      have : ∃ i, ¬ (x i = w i ∧ y i = z i) := by
        by_contra hc
        push Not at hc
        exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ x : ι → Bool, ∑ σ : ι → Fin 4, ∑ y, pauliString σ x y * A y x * pauliString σ z w
      = ∑ y, A y x * (if x = w ∧ y = z then (2 : ℂ) ^ Fintype.card ι else 0) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  simp only [this, ite_and, mul_ite, mul_zero]
  rw [Finset.sum_eq_single w]
  · simp [mul_comm]
  · intro x _ hx
    simp [hx]
  · simp

theorem trace_zero_of_outside (S : Set ι) (M : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hM : SupportedOn S M) (σ : ι → Fin 4) (d : ι) (hd : d ∉ S) (hσ : σ d ≠ 0) :
    Matrix.trace (pauliString σ * M) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, ph (σ d) k = - ph k (σ d) := by
    have : ∀ a : Fin 4, a ≠ 0 → ∃ k : Fin 4, ph a k = - ph k a := by
      intro a ha
      fin_cases a
      · exact absurd rfl ha
      · exact ⟨2, by simp [ph]⟩
      · exact ⟨3, by simp [ph]⟩
      · exact ⟨1, by simp [ph]⟩
    exact this _ hσ
  set τ : ι → Fin 4 := Function.update (fun _ => 0) d k with hτ
  have hτd : τ d = k := by simp [hτ]
  have hτo : ∀ i, i ≠ d → τ i = 0 := fun i hi => by simp [hτ, Function.update_of_ne hi]
  have anti : pauliString σ * pauliString τ = -(pauliString τ * pauliString σ) := by
    have e : (fun i => pmul (τ i) (σ i)) = fun i => pmul (σ i) (τ i) :=
      funext fun i => pmul_comm _ _
    have e2 : (∏ i, ph (σ i) (τ i)) = -∏ i, ph (τ i) (σ i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d),
        ← Finset.mul_prod_erase _ (fun i => ph (τ i) (σ i)) (Finset.mem_univ d), hτd, hk,
        neg_mul]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hτo i (Finset.ne_of_mem_erase hi), ph_zero_left, ph_zero_right]
    rw [ps_mul, ps_mul, e, e2, neg_smul]
  have hT : ∀ x y : ι → Bool, pauliString τ x y
      = if (∀ i, i ≠ d → x i = y i) then pauliMat k (x d) (y d) else 0 := by
    intro x y
    simp only [pauliString, Matrix.of_apply]
    split
    · rename_i h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d), hτd, Finset.prod_eq_one, mul_one]
      intro i hi
      have hid := Finset.ne_of_mem_erase hi
      rw [hτo i hid, h i hid]
      simp [pauliMat]
    · rename_i h
      push Not at h
      obtain ⟨i, hid, hi⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hτo i hid]
      simp [pauliMat, hi]
  have hset : ∀ x : ι → Bool, (Finset.univ.filter fun y : ι → Bool => ∀ i, i ≠ d → x i = y i)
      = Finset.univ.image (fun b => Function.update x d b) := by
    intro x
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y d, funext fun i => ?_⟩
      by_cases hi : i = d
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h i hi
    · rintro ⟨b, rfl⟩ i hi
      rw [Function.update_of_ne hi]
  have hinj : ∀ x : ι → Bool, Set.InjOn (fun b => Function.update x d b)
      (Finset.univ : Finset Bool) := by
    intro x a _ b _ h
    simpa using congrFun h d
  have hTM : ∀ x y : ι → Bool, (pauliString τ * M) x y
      = pauliMat k (x d) (y d) * M (Function.update x d (y d)) y := by
    intro x y
    simp only [Matrix.mul_apply, hT, ite_mul, zero_mul]
    rw [← Finset.sum_filter, hset, Finset.sum_image (hinj x)]
    rw [Finset.sum_eq_single (y d)]
    · simp
    · intro b _ hb
      have : M (Function.update x d b) y = 0 := hM.1 _ _ ⟨d, hd, by simpa using hb⟩
      rw [this, mul_zero]
    · simp
  have hMT : ∀ x y : ι → Bool, (M * pauliString τ) x y
      = M x (Function.update y d (x d)) * pauliMat k (x d) (y d) := by
    intro x y
    have hT' : ∀ z, pauliString τ z y
        = if (∀ i, i ≠ d → y i = z i) then pauliMat k (z d) (y d) else 0 := by
      intro z
      rw [hT]
      exact if_congr (forall₂_congr fun i _ => eq_comm) rfl rfl
    simp only [Matrix.mul_apply, hT', mul_ite, mul_zero]
    rw [← Finset.sum_filter, hset, Finset.sum_image (hinj y)]
    rw [Finset.sum_eq_single (x d)]
    · simp
    · intro b _ hb
      have : M x (Function.update y d b) = 0 :=
        hM.1 _ _ ⟨d, hd, by simpa using Ne.symm hb⟩
      rw [this, zero_mul]
    · simp
  have comm : pauliString τ * M = M * pauliString τ := by
    ext x y
    rw [hTM, hMT, mul_comm]
    congr 1
    by_cases h : ∀ i, i ∉ S → i ≠ d → x i = y i
    · refine hM.2 _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      · by_cases hid : i = d
        · subst hid; simp
        · rw [Function.update_of_ne hid]; exact h i hi hid
      · by_cases hid : i = d
        · subst hid; simp
        · rw [Function.update_of_ne hid]; exact h i hi hid
      · have hid : i ≠ d := fun e => hd (e ▸ hi)
        rw [Function.update_of_ne hid, Function.update_of_ne hid]
        exact ⟨rfl, rfl⟩
    · push Not at h
      obtain ⟨i, hi, hid, hne⟩ := h
      rw [hM.1 _ _ ⟨i, hi, by rwa [Function.update_of_ne hid]⟩,
        hM.1 _ _ ⟨i, hi, by rwa [Function.update_of_ne hid]⟩]
  have h1 : Matrix.trace (pauliString σ * M) = -Matrix.trace (pauliString σ * M) := by
    calc Matrix.trace (pauliString σ * M)
        = Matrix.trace (pauliString σ * M * (pauliString τ * pauliString τ)) := by
          rw [ps_sq, mul_one]
      _ = Matrix.trace ((pauliString σ * (M * pauliString τ)) * pauliString τ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (pauliString τ * (pauliString σ * (M * pauliString τ))) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((pauliString τ * pauliString σ) * (pauliString τ * M)) := by
          rw [comm]; simp only [Matrix.mul_assoc]
      _ = -Matrix.trace ((pauliString σ * pauliString τ) * (pauliString τ * M)) := by
          rw [anti, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
      _ = -Matrix.trace (pauliString σ * M) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliString τ) (pauliString τ), ps_sq,
            Matrix.one_mul]
  have h2 : (2 : ℂ) * Matrix.trace (pauliString σ * M) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Summands -/

variable {D : ℕ} {L : Fin D → ℕ} {q : ℕ}

theorem ps_unitary (σ : ι → Fin 4) :
    pauliString σ ∈ unitary (Matrix (ι → Bool) (ι → Bool) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ps_herm]
  exact ⟨ps_sq σ, ps_sq σ⟩

theorem norm_diag_le (M : Matrix (ι → Bool) (ι → Bool) ℂ) (x : ι → Bool) : ‖M x x‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single x (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ x)
  simp [Matrix.mulVec_single]

theorem norm_pauliCoeff_le (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (Z : Finset (Site L)) (σ : Dat L q → Fin 4) : |pauliCoeff h Z σ| ≤ ‖h Z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_pow, RCLike.norm_ofNat, div_le_iff₀ (by positivity)]
  have hn : ‖pauliString σ * h Z‖ = ‖h Z‖ :=
    CStarRing.norm_mem_unitary_mul _ (ps_unitary σ)
  calc ‖Matrix.trace (pauliString σ * h Z)‖
      ≤ ∑ x : Dat L q → Bool, ‖(pauliString σ * h Z) x x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : Dat L q → Bool, ‖h Z‖ :=
        Finset.sum_le_sum fun x _ => hn ▸ norm_diag_le _ x
    _ = ‖h Z‖ * 2 ^ Fintype.card (Dat L q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, mul_comm]
        push_cast
        ring

variable {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {R J : ℝ}

theorem coeff_real (hh : IsLocalHam R J h) (Z : Finset (Site L)) (σ : Dat L q → Fin 4) :
    ((pauliCoeff h Z σ : ℝ) : ℂ)
      = Matrix.trace (pauliString σ * h Z) / (2 : ℂ) ^ Fintype.card (Dat L q) := by
  have hr : star (Matrix.trace (pauliString σ * h Z)) = Matrix.trace (pauliString σ * h Z) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ps_herm, (hh.1 Z).eq,
      Matrix.trace_mul_comm]
  have : star (Matrix.trace (pauliString σ * h Z) / (2 : ℂ) ^ Fintype.card (Dat L q))
      = Matrix.trace (pauliString σ * h Z) / (2 : ℂ) ^ Fintype.card (Dat L q) := by
    rw [star_div₀, hr, star_pow, star_ofNat]
  exact Complex.conj_eq_iff_re.mp this

theorem Ham_eq (hh : IsLocalHam R J h) : Ham h = ∑ a : Summand h, summandMat a := by
  set F : Finset (Site L) × (Dat L q → Fin 4) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
    fun a => ((pauliCoeff h a.1 a.2 : ℝ) : ℂ) • pauliString a.2 with hF
  let P : Finset (Site L) × (Dat L q → Fin 4) → Prop :=
    fun a => (∀ d : Dat L q, d.1 ∉ a.1 → a.2 d = 0) ∧ pauliCoeff h a.1 a.2 ≠ 0
  classical
  have h1 : ∑ a : Summand h, summandMat a = ∑ a ∈ Finset.univ.filter P, F a :=
    (Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun x => by simp) F).symm
  have h2 : ∑ a ∈ Finset.univ.filter P, F a = ∑ a, F a := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    rw [Finset.mem_filter] at ha
    have hc : pauliCoeff h a.1 a.2 = 0 := by
      by_contra hc
      refine ha ⟨Finset.mem_univ _, fun d hd => ?_, hc⟩
      by_contra hσ
      apply hc
      have := trace_zero_of_outside (qubitsOf q a.1) (h a.1) (hh.2.1 a.1) a.2 d hd hσ
      rw [pauliCoeff, this, zero_div, Complex.zero_re]
    simp [hF, hc]
  rw [h1, h2, Fintype.sum_prod_type, Ham]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have e : ∀ σ : Dat L q → Fin 4, F (Z, σ)
      = ((2 : ℂ) ^ Fintype.card (Dat L q))⁻¹ •
        (Matrix.trace (pauliString σ * h Z) • pauliString σ) := by
    intro σ
    simp only [hF]
    rw [coeff_real hh, smul_smul, div_eq_inv_mul]
  simp only [e]
  rw [← Finset.smul_sum, ps_complete, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

theorem sum_color (hh : IsLocalHam R J h) {c : ℕ} (col : Summand h → Fin c) :
    ∑ j, colorHam col j = Ham h := by
  rw [Ham_eq hh]
  exact Finset.sum_fiberwise _ _ _

theorem summand_term_ne (a : Summand h) : h a.1.1 ≠ 0 := by
  intro h0
  apply a.2.2
  simp [pauliCoeff, h0]

theorem summand_nonempty (hh : IsLocalHam R J h) (a : Summand h) : a.1.1.Nonempty :=
  (hh.2.2.1 _ (summand_term_ne a)).1

theorem summand_coeff_le (hh : IsLocalHam R J h) (a : Summand h) :
    |pauliCoeff h a.1.1 a.1.2| ≤ J := by
  obtain ⟨x, hx⟩ := summand_nonempty hh a
  refine (norm_pauliCoeff_le h _ _).trans ?_
  refine le_trans ?_ (hh.2.2.2 x)
  exact Finset.single_le_sum (f := fun Z => ‖h Z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

def ball (y : Site L) (r : ℕ) : Finset (Site L) := Finset.univ.filter fun x => l1dist y x ≤ r

theorem card_ball (y : Site L) (r : ℕ) : (ball y r).card ≤ (2 * r + 1) ^ D := by
  have hb : ∀ x ∈ ball y r, ∀ j, Int.natAbs ((y j : ℤ) - (x j : ℤ)) ≤ r := by
    intro x hx j
    have hx' : l1dist y x ≤ r := (Finset.mem_filter.mp hx).2
    unfold l1dist at hx'
    exact le_trans (Finset.single_le_sum (f := fun j => Int.natAbs ((y j : ℤ) - (x j : ℤ)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hx'
  let f : Site L → (Fin D → Fin (2 * r + 1)) := fun x j =>
    Fin.ofNat (2 * r + 1) (((x j : ℤ) - (y j : ℤ) + r).toNat)
  have : (ball y r).card ≤ (Finset.univ : Finset (Fin D → Fin (2 * r + 1))).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb' hab
    funext j
    have h1 := hb a ha j
    have h2 := hb b hb' j
    have h3 := congrArg Fin.val (congrFun hab j)
    simp only [f, Fin.val_ofNat] at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact Fin.ext (by omega)
  simpa using this

def NZ (D q ρ : ℕ) : ℕ := 2 ^ ((2 * ρ + 1) ^ D) * 4 ^ (q * (2 * ρ + 1) ^ D)

theorem summand_subset_ball (hh : IsLocalHam R J h) (a : Summand h) (y : Site L)
    (hy : y ∈ a.1.1) : a.1.1 ⊆ ball y ⌊R⌋₊ := by
  intro x hx
  have hd := (hh.2.2.1 _ (summand_term_ne a)).2
  have h1 : l1dist y x ≤ diam a.1.1 :=
    le_trans (Finset.le_sup (f := fun x => l1dist y x) hx)
      (Finset.le_sup (f := fun y => a.1.1.sup fun x => l1dist y x) hy)
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.le_floor (le_trans (by exact_mod_cast h1) hd)

theorem card_summands_at (hh : IsLocalHam R J h) (y : Site L) :
    (Finset.univ.filter fun a : Summand h => y ∈ a.1.1).card ≤ NZ D q ⌊R⌋₊ := by
  set B := ball y ⌊R⌋₊ with hB
  let T := B.powerset ×ˢ (Finset.univ : Finset (B → Fin q → Fin 4))
  let f : Summand h → Finset (Site L) × (B → Fin q → Fin 4) :=
    fun a => (a.1.1, fun z k => a.1.2 (z.1, k))
  have h1 : (Finset.univ.filter fun a : Summand h => y ∈ a.1.1).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun a ha => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at ha
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      exact Finset.mem_powerset.mpr (summand_subset_ball hh a y ha.2)
    · intro a ha b _ hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨e1, e2⟩ := Prod.mk.inj hab
      refine Subtype.ext (Prod.ext e1 (funext fun d => ?_))
      by_cases hd : d.1 ∈ a.1.1
      · have hdB : d.1 ∈ B := summand_subset_ball hh a y ha.2 hd
        exact congrFun (congrFun e2 ⟨d.1, hdB⟩) d.2
      · rw [a.2.1 d hd, b.2.1 d (e1 ▸ hd)]
  refine h1.trans ?_
  have hc : B.card ≤ (2 * ⌊R⌋₊ + 1) ^ D := card_ball y _
  have e : T.card = 2 ^ B.card * 4 ^ (q * B.card) := by
    simp only [T, Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, ← pow_mul]
  rw [e, NZ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hc)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hc))

theorem summandMat_comm (a b : Summand h) (hab : Disjoint a.1.1 b.1.1) :
    summandMat a * summandMat b = summandMat b * summandMat a := by
  have : ∀ d, a.1.2 d = 0 ∨ b.1.2 d = 0 := by
    intro d
    by_cases hd : d.1 ∈ a.1.1
    · exact Or.inr (b.2.1 d (Finset.disjoint_left.mp hab hd))
    · exact Or.inl (a.2.1 d hd)
  simp only [summandMat, Matrix.smul_mul, Matrix.mul_smul, ps_comm_of_disjoint _ _ this]
  exact smul_comm _ _ _

theorem star_X {c : ℕ} (col : Summand h → Fin c) (j : Fin c) :
    star (-(Complex.I • colorHam col j)) = -(-(Complex.I • colorHam col j)) := by
  have hH : star (colorHam col j) = colorHam col j := by
    rw [colorHam, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [summandMat, star_smul, Matrix.star_eq_conjTranspose (pauliString _), ps_herm,
      Complex.star_def, Complex.conj_ofReal]
  rw [star_neg, star_smul, hH, Complex.star_def, Complex.conj_I, neg_smul]

/-! ### Suzuki as a word -/

theorem evol_eq {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (t : ℝ) :
    evol G t = exp (t • (-(Complex.I • G))) := by
  rw [evol]
  congr 1
  rw [← Complex.coe_smul t, smul_neg, smul_smul, mul_comm, neg_smul]

theorem suzuki_eq {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (Hc : Fin c → Matrix n n ℂ)
    (k : ℕ) (s : ℝ) :
    suzukiAux Hc k s = word (fun j => -(Complex.I • Hc j)) (stages c k) s := by
  induction k generalizing s with
  | zero =>
    have e : (List.ofFn fun j => evol (Hc j) (s / 2))
        = (base c).map fun g => exp ((g.1 * s) • (-(Complex.I • Hc g.2))) := by
      rw [base, List.map_ofFn]
      congr 1
      funext j
      rw [evol_eq, Function.comp]
      congr 2
      ring
    rw [suzukiAux, suzuki2, e, stages, word_append]
    simp only [word, List.map_reverse]
  | succ k ih =>
    rw [suzukiAux, word_stages_succ]
    simp only [ih, sq]
    have : suzukiCoeff (k+2) = sCoeff (k+2) := rfl
    rw [this]
    simp only [mul_assoc]

end OptLocalHamSim.Dev.Suz
end

section
open scoped Matrix Matrix.Norms.L2Operator
open NormedSpace

namespace OptLocalHamSim.Dev.Suz

variable {D : ℕ} {L : Fin D → ℕ} {q : ℕ}
  {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {R J : ℝ}

/-! ### Colour Hamiltonians -/

variable {c : ℕ} (col : Summand h → Fin c)

noncomputable def beta (p : ℕ) : ℝ := ∑ w : Fin (p+1) → Fin c, ‖nestedComm (colorHam col) p w‖

theorem nest_color (k : ℕ) (c0 : Fin c) (w : Fin k → Fin c) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      nest (fun j => -(Complex.I • colorHam col j)) (List.ofFn w)
          (-(Complex.I • colorHam col c0))
        = z • nestedComm (colorHam col) k (Fin.cons c0 w) := by
  induction k with
  | zero =>
    refine ⟨-Complex.I, by simp, ?_⟩
    simp [nest, nestedComm, neg_smul]
  | succ k ih =>
    obtain ⟨z, hz, e⟩ := ih (fun i => w i.castSucc)
    refine ⟨z * Complex.I, by simp [hz], ?_⟩
    have h1 : (fun i : Fin (k+1) => (Fin.cons c0 w : Fin (k+2) → Fin c) i.castSucc)
        = Fin.cons c0 (fun i => w i.castSucc) := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => simp [← Fin.succ_castSucc]
    have h2 : (Fin.cons c0 w : Fin (k+2) → Fin c) (Fin.last (k+1)) = w (Fin.last k) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [List.ofFn_succ', List.concat_eq_append, nest_append, e, nestedComm, h1, h2]
    generalize nestedComm (colorHam col) k (Fin.cons c0 fun i => w i.castSucc) = N
    simp only [nest, List.foldl_cons, List.foldl_nil]
    generalize colorHam col (w (Fin.last k)) = G
    simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_neg, smul_smul,
      neg_neg]
    rw [mul_comm Complex.I z]
    abel

theorem nest_le_beta (p : ℕ) (c0 : Fin c) (w : List (Fin c)) (hw : w.length = p) :
    ‖nest (fun j => -(Complex.I • colorHam col j)) w (-(Complex.I • colorHam col c0))‖
      ≤ beta col p := by
  subst hw
  obtain ⟨z, hz, e⟩ := nest_color col w.length c0 w.get
  rw [List.ofFn_get] at e
  rw [e, norm_smul, hz, one_mul]
  exact Finset.single_le_sum (f := fun u => ‖nestedComm (colorHam col) w.length u‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

/-! ### Lemma 6 -/

theorem suzuki_order_data (hh : IsLocalHam R J h) (p : ℕ) (hp : Even p) (hp2 : 2 ≤ p) :
    (∀ s : ℝ, ‖Mgen (fun j => -(Complex.I • colorHam col j)) (stages c (p/2-1)) s‖
        ≤ Cst (stages c (p/2-1)) p * beta col p * |s| ^ p) ∧
    (∀ s : ℝ, ‖suzuki (colorHam col) p s - evol (Ham h) s‖
        ≤ Cst (stages c (p/2-1)) p * beta col p * |s| ^ (p+1)) := by
  set X := fun j => -(Complex.I • colorHam col j) with hX
  have hskew : ∀ j, star (X j) = -X j := fun j => star_X col j
  have hk : 2 * (p/2-1) + 3 = p + 1 := by
    obtain ⟨m, hm⟩ := hp
    omega
  have hbeta : 0 ≤ beta col p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hord := order X (p/2-1)
  rw [hk] at hord
  obtain ⟨h1, h2⟩ := main_est X hskew (stages c (p/2-1)) p (beta col p) hbeta
    (fun c0 w hw => nest_le_beta col p c0 w hw) hord
  refine ⟨h1, fun s => ?_⟩
  have e1 : suzuki (colorHam col) p s = word X (stages c (p/2-1)) s := suzuki_eq _ _ _
  have e2 : evol (Ham h) s = exp (s • ∑ j, X j) := by
    rw [evol_eq, hX, Finset.sum_neg_distrib, ← Finset.smul_sum, sum_color hh]
  rw [e1, e2]
  exact h2 s

end OptLocalHamSim.Dev.Suz

namespace OptLocalHamSim

open OptLocalHamSim.Dev.Suz

end OptLocalHamSim
end

section
open scoped Matrix Matrix.Norms.L2Operator Nat
open NormedSpace

namespace OptLocalHamSim.Dev.Suz

/-! ### Exponential of an involution -/

theorem exp_involution {A : Type*} [CStarAlgebra A] (P : A) (hP : P * P = 1) (w : ℂ) :
    exp (w • P) = Complex.cosh w • (1 : A) + Complex.sinh w • P := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set Y : A := w • P with hY
  set f : ℝ → A := fun t => Complex.cosh (t * w) • (1 : A) + Complex.sinh (t * w) • P with hf
  have hf' : ∀ t : ℝ, HasDerivAt f (Y * f t) t := by
    intro t
    have hm : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    have h1 : HasDerivAt (fun t : ℝ => Complex.cosh (t * w)) (Complex.sinh (t * w) * w) t :=
      (Complex.hasDerivAt_cosh _).comp t hm
    have h2 : HasDerivAt (fun t : ℝ => Complex.sinh (t * w)) (Complex.cosh (t * w) * w) t :=
      (Complex.hasDerivAt_sinh _).comp t hm
    refine ((h1.smul_const (1 : A)).add (h2.smul_const P)).congr_deriv ?_
    simp only [hf, hY, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hP, smul_smul]
    exact add_comm _ _
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • (-Y)) * f t) 0 t := by
    intro t
    refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) t).mul (hf' t)).congr_deriv ?_
    rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun t : ℝ => exp (t • (-Y)) * f t)
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  have h0 : f 0 = 1 := by simp [hf]
  simp only [one_smul, zero_smul, exp_zero, one_mul, h0] at hconst
  have h1 : f 1 = exp Y := by
    have := congrArg (fun z => exp Y * z) hconst
    simp only [mul_one] at this
    rw [← mul_assoc, ← exp_add_of_commute ((Commute.refl Y).neg_right), add_neg_cancel, exp_zero,
      one_mul] at this
    exact this
  rw [← h1]
  simp [hf]

theorem conj_involution {A : Type*} [CStarAlgebra A] (P Q : A) (hP : P * P = 1) (z : ℂ)
    (hanti : Q * P = -(P * Q)) :
    exp (z • P) * Q * exp ((-z) • P)
      = (Complex.exp (2*z) / 2) • (Q + P * Q) + (Complex.exp (-(2*z)) / 2) • (Q - P * Q) := by
  have hPQP : P * Q * P = -Q := by
    rw [mul_assoc, hanti, mul_neg, ← mul_assoc, hP, one_mul]
  have e1 : (Complex.exp (2*z) / 2) • (Q + P * Q) + (Complex.exp (-(2*z)) / 2) • (Q - P * Q)
      = Complex.cosh (2*z) • Q + Complex.sinh (2*z) • (P * Q) := by
    rw [Complex.cosh, Complex.sinh]; module
  rw [e1, exp_involution P hP, exp_involution P hP, Complex.cosh_neg, Complex.sinh_neg,
    Complex.cosh_two_mul, Complex.sinh_two_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hanti, hPQP,
    smul_neg, neg_smul, mul_neg, smul_smul, neg_neg]
  module

theorem conj_involution_comm {A : Type*} [CStarAlgebra A] (P Q : A) (hP : P * P = 1) (z : ℂ)
    (hc : Commute P Q) :
    exp (z • P) * Q * exp ((-z) • P) = Q := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : Commute (exp (z • P)) Q := (hc.smul_left z).exp_left
  rw [h1.eq, mul_assoc, ← exp_add_of_commute (((Commute.refl P).smul_left _).smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, exp_zero, mul_one]

/-! ### Table entries -/

variable {D : ℕ} {L : Fin D → ℕ} {q : ℕ}
  {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ} {R : ℝ}

structure Entry (L : Fin D → ℕ) (q : ℕ) where
  x : Site L
  c : ℂ
  ω : ℝ
  σ : Dat L q → Fin 4

noncomputable def val (e : Entry L q) (s : ℝ) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  (e.c * Complex.exp (Complex.I * (e.ω : ℂ) * (s : ℂ))) • pauliString e.σ

noncomputable def Ys (a : Summand h) : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
  -(Complex.I • summandMat a)

theorem star_Ys (a : Summand h) : star (Ys a) = -Ys a := by
  have hH : star (summandMat a) = summandMat a := by
    rw [summandMat, star_smul, Matrix.star_eq_conjTranspose (pauliString _), ps_herm,
      Complex.star_def, Complex.conj_ofReal]
  rw [Ys, star_neg, star_smul, hH, Complex.star_def, Complex.conj_I, neg_smul]

noncomputable def coef (a : Summand h) : ℝ := pauliCoeff h a.1.1 a.1.2

open Classical in
noncomputable def step (g : ℝ × Summand h) (e : Entry L q) : List (Entry L q) :=
  if Commute (pauliString g.2.1.2) (pauliString e.σ) then [e]
  else
    let ζ0 : ℂ := ∏ i, ph (g.2.1.2 i) (e.σ i)
    let τ : Dat L q → Fin 4 := fun i => pmul (g.2.1.2 i) (e.σ i)
    let w : ℝ := 2 * (g.1 * coef g.2)
    [⟨e.x, e.c / 2, e.ω + w, e.σ⟩, ⟨e.x, e.c * ζ0 / 2, e.ω + w, τ⟩,
     ⟨e.x, e.c / 2, e.ω - w, e.σ⟩, ⟨e.x, -(e.c * ζ0) / 2, e.ω - w, τ⟩]

noncomputable def run : List (ℝ × Summand h) → List (Entry L q) → List (Entry L q)
  | [], es => es
  | g :: l, es => run l (es.flatMap (step g))

theorem run_append (l l' : List (ℝ × Summand h)) (es : List (Entry L q)) :
    run (l ++ l') es = run l' (run l es) := by
  induction l generalizing es with
  | nil => rfl
  | cons g l ih => exact ih _

theorem step_sum (g : ℝ × Summand h) (e : Entry L q) (s : ℝ) :
    ((step g e).map fun e' => val e' s).sum
      = exp ((-(g.1 * s)) • Ys g.2) * val e s * exp ((g.1 * s) • Ys g.2) := by
  set P := pauliString g.2.1.2 with hP
  set z : ℂ := Complex.I * ((g.1 * s * coef g.2 : ℝ) : ℂ) with hz
  have hP2 : P * P = 1 := ps_sq _
  have e1 : (-(g.1 * s)) • Ys g.2 = z • P := by
    rw [Ys, summandMat, ← Complex.coe_smul (-(g.1 * s)), ← hP, hz, coef]
    simp only [smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast; ring
  have e2 : (g.1 * s) • Ys g.2 = (-z) • P := by
    rw [neg_smul z, ← e1, neg_smul, neg_neg]
  rw [e1, e2]
  have hv : exp (z • P) * val e s * exp ((-z) • P)
      = (e.c * Complex.exp (Complex.I * (e.ω : ℂ) * (s : ℂ))) •
        (exp (z • P) * pauliString e.σ * exp ((-z) • P)) := by
    rw [val, mul_smul_comm, smul_mul_assoc]
  rw [hv, step]
  split
  · rename_i hc
    rw [conj_involution_comm P _ hP2 z hc]
    simp [val]
  · rename_i hc
    have hanti : pauliString e.σ * P = -(P * pauliString e.σ) := by
      rcases ps_comm_or_anti g.2.1.2 e.σ with h1 | h1
      · exact absurd h1 hc
      · exact h1
    rw [conj_involution P _ hP2 z hanti, hP, ps_mul]
    have a1 : Complex.exp (Complex.I * ((e.ω + 2 * (g.1 * coef g.2) : ℝ) : ℂ) * (s : ℂ))
        = Complex.exp (Complex.I * (e.ω : ℂ) * (s : ℂ)) * Complex.exp (2 * z) := by
      rw [← Complex.exp_add, hz]; congr 1; push_cast; ring
    have a2 : Complex.exp (Complex.I * ((e.ω - 2 * (g.1 * coef g.2) : ℝ) : ℂ) * (s : ℂ))
        = Complex.exp (Complex.I * (e.ω : ℂ) * (s : ℂ)) * Complex.exp (-(2 * z)) := by
      rw [← Complex.exp_add, hz]; congr 1; push_cast; ring
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val, a1, a2]
    module

theorem run_sum (l : List (ℝ × Summand h)) (es : List (Entry L q)) (s : ℝ) :
    ((run l es).map fun e => val e s).sum = conj Ys s l (es.map fun e => val e s).sum := by
  induction l generalizing es with
  | nil => rfl
  | cons g l ih =>
    rw [run, ih, conj]
    congr 1
    induction es with
    | nil => simp
    | cons e es ihe =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ihe, step_sum, List.map_cons,
        List.sum_cons, mul_add, add_mul]

/-! ### Support, count and size bounds -/

def Good (x : Site L) (U : Finset (Site L)) (C W : ℝ) (e : Entry L q) : Prop :=
  e.x = x ∧ (∀ d, e.σ d ≠ 0 → d.1 ∈ U) ∧ ‖e.c‖ ≤ C ∧ |e.ω| ≤ W

theorem Good.mono {x : Site L} {U U' : Finset (Site L)} {C W W' : ℝ} {e : Entry L q}
    (he : Good x U C W e) (hU : U ⊆ U') (hW : W ≤ W') : Good x U' C W' e :=
  ⟨he.1, fun d hd => hU (he.2.1 d hd), he.2.2.1, he.2.2.2.trans hW⟩

theorem length_flatMap_le {α β : Type*} (f : α → List β) (n : ℕ) (l : List α)
    (hf : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul, one_mul, add_comm]
    exact add_le_add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (hf a (List.mem_cons_self ..))

theorem run_stage (x : Site L) (S0 : Finset (Site L)) (C Θ : ℝ) (hΘ : 0 ≤ Θ)
    (gl : List (ℝ × Summand h))
    (hdis : gl.Pairwise fun g g' => Disjoint g.2.1.1 g'.2.1.1)
    (hθ : ∀ g ∈ gl, |g.1| ≤ Θ ∧ |coef g.2| ≤ 1)
    (es : List (Entry L q)) (T : Finset (Site L)) (W : ℝ)
    (hT : ∀ g ∈ gl, Disjoint g.2.1.1 T) (hes : ∀ e ∈ es, Good x (S0 ∪ T) C W e) :
    (run gl es).length ≤ es.length * 4 ^ (gl.filter fun g => ¬ Disjoint g.2.1.1 S0).length ∧
    ∀ e ∈ run gl es, Good x
      (S0 ∪ T ∪ (gl.filter fun g => ¬ Disjoint g.2.1.1 S0).toFinset.biUnion fun g => g.2.1.1) C
      (W + 2 * Θ * (gl.filter fun g => ¬ Disjoint g.2.1.1 S0).length) e := by
  induction gl generalizing es T W with
  | nil =>
    refine ⟨by simp [run], fun e he => ?_⟩
    exact (hes e he).mono Finset.subset_union_left (by simp)
  | cons g gl ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdis
    have hθ' : ∀ g' ∈ gl, |g'.1| ≤ Θ ∧ |coef g'.2| ≤ 1 :=
      fun g' hg' => hθ g' (List.mem_cons_of_mem _ hg')
    by_cases hmeet : Disjoint g.2.1.1 S0
    · have hstep : es.flatMap (step g) = es := by
        have : ∀ e ∈ es, step g e = [e] := by
          intro e he
          rw [step, if_pos]
          refine ps_comm_of_disjoint _ _ fun d => ?_
          by_cases hd : d.1 ∈ g.2.1.1
          · right
            by_contra hc
            have := (hes e he).2.1 d hc
            rcases Finset.mem_union.mp this with h1 | h1
            · exact Finset.disjoint_left.mp hmeet hd h1
            · exact Finset.disjoint_left.mp (hT g (List.mem_cons_self ..)) hd h1
          · exact Or.inl (g.2.2.1 d hd)
        rw [List.flatMap_congr this, List.flatMap_singleton']
      have hf : (g :: gl).filter (fun g => ¬ Disjoint g.2.1.1 S0)
          = gl.filter (fun g => ¬ Disjoint g.2.1.1 S0) := by
        rw [List.filter_cons_of_neg]
        simpa using hmeet
      rw [hf, run, hstep]
      exact ih htail hθ' es T W (fun g' hg' => hT g' (List.mem_cons_of_mem _ hg')) hes
    · have hf : (g :: gl).filter (fun g => ¬ Disjoint g.2.1.1 S0)
          = g :: gl.filter (fun g => ¬ Disjoint g.2.1.1 S0) := by
        rw [List.filter_cons_of_pos]
        simpa using hmeet
      have hg := hθ g (List.mem_cons_self ..)
      have hw : |2 * (g.1 * coef g.2)| ≤ 2 * Θ := by
        rw [abs_mul, abs_two, abs_mul]
        have : |g.1| * |coef g.2| ≤ Θ * 1 := mul_le_mul hg.1 hg.2 (abs_nonneg _) hΘ
        linarith
      have hlen : (es.flatMap (step g)).length ≤ es.length * 4 := by
        refine length_flatMap_le _ _ _ fun e _ => ?_
        rw [step]; split <;> simp
      have hes' : ∀ e' ∈ es.flatMap (step g), Good x (S0 ∪ (T ∪ g.2.1.1)) C (W + 2 * Θ) e' := by
        intro e' he'
        obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp he'
        have G := hes e he
        have hsub : S0 ∪ T ⊆ S0 ∪ (T ∪ g.2.1.1) :=
          Finset.union_subset_union_right Finset.subset_union_left
        rw [step] at he'
        split at he'
        · rw [List.mem_singleton] at he'
          subst he'
          exact G.mono hsub (by linarith)
        · have hτ : ∀ d : Dat L q, pmul (g.2.1.2 d) (e.σ d) ≠ 0 → d.1 ∈ S0 ∪ (T ∪ g.2.1.1) := by
            intro d hd
            by_cases h1 : g.2.1.2 d = 0
            · rw [h1, pmul_zero_left] at hd
              exact hsub (G.2.1 d hd)
            · have : d.1 ∈ g.2.1.1 := by
                by_contra hc
                exact h1 (g.2.2.1 d hc)
              exact Finset.mem_union_right _ (Finset.mem_union_right _ this)
          have hσ : ∀ d : Dat L q, e.σ d ≠ 0 → d.1 ∈ S0 ∪ (T ∪ g.2.1.1) :=
            fun d hd => hsub (G.2.1 d hd)
          have hc0 : 0 ≤ ‖e.c‖ := norm_nonneg _
          have hphi : ‖∏ i, ph (g.2.1.2 i) (e.σ i)‖ = 1 := by
            rw [norm_prod]
            exact Finset.prod_eq_one fun i _ => norm_ph _ _
          have n1 : ‖e.c / 2‖ ≤ C := by
            rw [norm_div, RCLike.norm_ofNat]; have := G.2.2.1; linarith
          have n2 : ‖e.c * (∏ i, ph (g.2.1.2 i) (e.σ i)) / 2‖ ≤ C := by
            rw [norm_div, norm_mul, hphi, mul_one, RCLike.norm_ofNat]
            have := G.2.2.1; linarith
          have n3 : ‖-(e.c * ∏ i, ph (g.2.1.2 i) (e.σ i)) / 2‖ ≤ C := by
            rw [neg_div, norm_neg]; exact n2
          have w1 : |e.ω + 2 * (g.1 * coef g.2)| ≤ W + 2 * Θ :=
            (abs_add_le _ _).trans (add_le_add G.2.2.2 hw)
          have w2 : |e.ω - 2 * (g.1 * coef g.2)| ≤ W + 2 * Θ :=
            (abs_sub _ _).trans (add_le_add G.2.2.2 hw)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl | rfl | rfl
          · exact ⟨G.1, hσ, n1, w1⟩
          · exact ⟨G.1, hτ, n2, w1⟩
          · exact ⟨G.1, hσ, n1, w2⟩
          · exact ⟨G.1, hτ, n3, w2⟩
      have hT' : ∀ g' ∈ gl, Disjoint g'.2.1.1 (T ∪ g.2.1.1) := by
        intro g' hg'
        exact Finset.disjoint_union_right.mpr
          ⟨hT g' (List.mem_cons_of_mem _ hg'), (hhead g' hg').symm⟩
      obtain ⟨i1, i2⟩ := ih htail hθ' (es.flatMap (step g)) (T ∪ g.2.1.1) (W + 2 * Θ) hT' hes'
      rw [hf, run]
      constructor
      · refine i1.trans ?_
        rw [List.length_cons, pow_succ, ← mul_assoc, mul_right_comm]
        exact Nat.mul_le_mul_right _ hlen
      · intro e he
        refine (i2 e he).mono ?_ (le_of_eq ?_)
        · rw [List.toFinset_cons, Finset.biUnion_insert]
          intro y hy
          simp only [Finset.mem_union] at hy ⊢
          tauto
        · rw [List.length_cons]; push_cast; ring

theorem count_meet (S0 : Finset (Site L)) (gl : List (ℝ × Summand h))
    (hdis : gl.Pairwise fun g g' => Disjoint g.2.1.1 g'.2.1.1) :
    (gl.filter fun g => ¬ Disjoint g.2.1.1 S0).length ≤ S0.card := by
  induction gl generalizing S0 with
  | nil => simp
  | cons g gl ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdis
    by_cases hmeet : Disjoint g.2.1.1 S0
    · rw [List.filter_cons_of_neg (by simpa using hmeet)]
      exact ih S0 htail
    · rw [List.filter_cons_of_pos (by simpa using hmeet), List.length_cons]
      have h1 := ih (S0 \ g.2.1.1) htail
      have h2 : gl.filter (fun g => ¬ Disjoint g.2.1.1 S0)
          = gl.filter (fun g' => ¬ Disjoint g'.2.1.1 (S0 \ g.2.1.1)) := by
        refine List.filter_congr fun g' hg' => ?_
        have : Disjoint g'.2.1.1 S0 ↔ Disjoint g'.2.1.1 (S0 \ g.2.1.1) := by
          constructor
          · exact fun h => h.mono_right Finset.sdiff_subset
          · intro h
            rw [Finset.disjoint_left] at h ⊢
            intro y hy hy0
            exact h hy (Finset.mem_sdiff.mpr
              ⟨hy0, Finset.disjoint_left.mp (hhead g' hg').symm hy⟩)
        simp [this]
      rw [h2]
      have h3 : (S0 \ g.2.1.1).card < S0.card := by
        obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hmeet
        exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs =>
          (Finset.mem_sdiff.mp (hs hy2)).2 hy1⟩
      omega

theorem l1dist_triangle (x y z : Site L) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by omega

/-! ### Stages as gates -/

variable {c : ℕ} (col : Summand h → Fin c)

noncomputable def cls (j : Fin c) : List (Summand h) :=
  (Finset.univ.filter fun a => col a = j).toList

noncomputable def stageGates (g : ℝ × Fin c) : List (ℝ × Summand h) :=
  (cls col g.2).map fun a => (g.1, a)

noncomputable def gatesOf (w : List (ℝ × Fin c)) : List (ℝ × Summand h) :=
  w.flatMap (stageGates col)

theorem mem_cls (j : Fin c) (a : Summand h) : a ∈ cls col j ↔ col a = j := by
  simp [cls]

theorem stage_pairwise (hcol : IsProperColoring col) (g : ℝ × Fin c) :
    (stageGates col g).Pairwise fun g g' => Disjoint g.2.1.1 g'.2.1.1 := by
  rw [stageGates, List.pairwise_map]
  have hnd : (cls col g.2).Nodup := Finset.nodup_toList _
  refine hnd.pairwise_of_forall_ne fun a ha b hb hab => ?_
  exact hcol a b hab (((mem_cls col _ _).mp ha).trans ((mem_cls col _ _).mp hb).symm)

theorem word_stage (hcol : IsProperColoring col) (g : ℝ × Fin c) (s : ℝ) :
    word Ys (stageGates col g) s
      = exp ((g.1 * s) • -(Complex.I • colorHam col g.2)) := by
  letI : NormedAlgebra ℚ (Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum : -(Complex.I • colorHam col g.2) = ((cls col g.2).map fun a => Ys a).sum := by
    rw [cls, Finset.sum_map_toList]
    simp only [Ys]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, colorHam]
  have key : ∀ l : List (Summand h), l.Nodup → (∀ a ∈ l, col a = g.2) →
      word Ys (l.map fun a => (g.1, a)) s = exp ((g.1 * s) • (l.map fun a => Ys a).sum) := by
    intro l
    induction l with
    | nil => intro _ _; simp [exp_zero]
    | cons a l ih =>
      intro hnd hc
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, word_cons, ih hnd' fun b hb => hc b (List.mem_cons_of_mem _ hb),
        List.map_cons, List.sum_cons, smul_add, exp_add_of_commute]
      refine (Commute.smul_left ?_ _).smul_right _
      refine Commute.list_sum_right _ _ fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have hab : a ≠ b := fun e => ha (e ▸ hb)
      have hd : Disjoint a.1.1 b.1.1 := hcol a b hab
        ((hc a (List.mem_cons_self ..)).trans (hc b (List.mem_cons_of_mem _ hb)).symm)
      have : Commute (summandMat a) (summandMat b) := summandMat_comm a b hd
      exact ((this.smul_left _).smul_right _).neg_left.neg_right
  rw [hsum]
  exact key _ (Finset.nodup_toList _) fun a ha => (mem_cls col _ _).mp ha

theorem word_gates (hcol : IsProperColoring col) (w : List (ℝ × Fin c)) (s : ℝ) :
    word Ys (gatesOf col w) s = word (fun j => -(Complex.I • colorHam col j)) w s := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [gatesOf, List.flatMap_cons, word_append, word_cons, word_stage col hcol]
    exact congrArg _ ih

noncomputable def Vr (D r : ℕ) : ℕ := (2 * r + 1) ^ D

noncomputable def Len (D ρ0 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, r => 4 ^ Vr D r * Len D ρ0 n (r + ρ0)

noncomputable def Om (D ρ0 : ℕ) (Θ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, r => 2 * Θ * Vr D r + Om D ρ0 Θ n (r + ρ0)

theorem Om_nonneg (D ρ0 : ℕ) (Θ : ℝ) (hΘ : 0 ≤ Θ) (n r : ℕ) : 0 ≤ Om D ρ0 Θ n r := by
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Om]
    have := ih (r + ρ0)
    positivity

theorem run_gates (hh : IsLocalHam R 1 h) (hcol : IsProperColoring col) (Θ C : ℝ) (hΘ : 0 ≤ Θ)
    (x : Site L) (w : List (ℝ × Fin c)) (hw : ∀ g ∈ w, |g.1| ≤ Θ) (r : ℕ) (W : ℝ)
    (es : List (Entry L q)) (hes : ∀ e ∈ es, Good x (ball x r) C W e) :
    (run (gatesOf col w) es).length ≤ es.length * Len D ⌊R⌋₊ w.length r ∧
    ∀ e ∈ run (gatesOf col w) es,
      Good x (ball x (r + w.length * ⌊R⌋₊)) C (W + Om D ⌊R⌋₊ Θ w.length r) e := by
  induction w generalizing r W es with
  | nil =>
    refine ⟨by simp [gatesOf, run, Len], fun e he => ?_⟩
    simpa [Om] using hes e he
  | cons g w ih =>
    have hg : gatesOf col (g :: w) = stageGates col g ++ gatesOf col w := rfl
    rw [hg, run_append]
    have hpw := stage_pairwise col hcol g
    have hst := run_stage x (ball x r) C Θ hΘ (stageGates col g) hpw (fun g' hg' => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg'
      exact ⟨hw g (List.mem_cons_self ..), summand_coeff_le hh a⟩) es ∅ W
      (fun _ _ => Finset.disjoint_empty_right _)
      (fun e he => by rw [Finset.union_empty]; exact hes e he)
    have hcount : ((stageGates col g).filter fun g' => ¬ Disjoint g'.2.1.1 (ball x r)).length
        ≤ Vr D r := (count_meet _ _ hpw).trans (card_ball _ _)
    have hes' : ∀ e ∈ run (stageGates col g) es,
        Good x (ball x (r + ⌊R⌋₊)) C (W + 2 * Θ * Vr D r) e := by
      intro e he
      refine (hst.2 e he).mono ?_ ?_
      · rw [Finset.union_empty]
        refine Finset.union_subset (fun y hy => ?_) (Finset.biUnion_subset.mpr fun g' hg' => ?_)
        · simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          omega
        · rw [List.mem_toFinset, List.mem_filter] at hg'
          have hm : ¬ Disjoint g'.2.1.1 (ball x r) := by simpa using hg'.2
          obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hm
          intro z hz
          have h1 := summand_subset_ball hh g'.2 y hy1 hz
          simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy2 h1 ⊢
          exact (l1dist_triangle x y z).trans (add_le_add hy2 h1)
      · have : ((stageGates col g).filter fun g' => ¬ Disjoint g'.2.1.1 (ball x r)).length
            ≤ Vr D r := hcount
        have h2 : (0:ℝ) ≤ 2 * Θ := by linarith
        have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr this) h2
        linarith
    obtain ⟨i1, i2⟩ := ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')) (r + ⌊R⌋₊) _ _ hes'
    constructor
    · refine i1.trans ?_
      rw [List.length_cons, Len, ← mul_assoc]
      refine Nat.mul_le_mul_right _ (hst.1.trans (Nat.mul_le_mul_left _ ?_))
      exact Nat.pow_le_pow_right (by omega) hcount
    · intro e he
      have := i2 e he
      have er : r + ⌊R⌋₊ + w.length * ⌊R⌋₊ = r + (g :: w).length * ⌊R⌋₊ := by
        rw [List.length_cons]; ring
      rw [er] at this
      refine this.mono le_rfl (le_of_eq ?_)
      rw [List.length_cons, Om]; ring

theorem countP_flatMap_le {α β : Type*} (p : β → Bool) (f : α → List β) (b : α → ℕ)
    (l : List α) (hf : ∀ a ∈ l, (f a).countP p ≤ b a) :
    (l.flatMap f).countP p ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
    exact add_le_add (hf a (List.mem_cons_self ..))
      (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (f : α → List β) (g : β → M)
    (l : List α) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem length_eq_sum_countP {α κ : Type*} [Fintype κ] [DecidableEq κ] (k : α → κ) (l : List α) :
    l.length = ∑ y : κ, l.countP fun e => decide (k e = y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.countP_cons, Finset.sum_add_distrib, ← ih,
      decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_fin_getElem {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) :
    ∑ i : Fin l.length, g l[i.1] = (l.map g).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

theorem card_fin_filter {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin l.length => p l[i.1]).card
      = l.countP fun a => decide (p a) := by
  rw [Finset.card_filter, sum_fin_getElem l (fun a => if p a then 1 else 0)]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih, add_comm]
    simp

end OptLocalHamSim.Dev.Suz

namespace OptLocalHamSim

open OptLocalHamSim.Dev.Suz

theorem chk_lemma_7 (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (R : ℝ) (p : ℕ) (hp : Even p) (hp2 : 2 ≤ p) (c : ℕ) :
    ∃ (Ctab : ℝ) (B ρ : ℕ) (cs ωs : ℝ), 1 ≤ cs ∧ 1 ≤ ωs ∧
      ∀ (L : Fin D → ℕ) (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
        IsLocalHam R 1 h →
        ∀ col : Summand h → Fin c, IsProperColoring col →
          ∃ (A : ℕ) (x : Fin A → Site L) (cc : Fin A → ℂ) (ω : Fin A → ℝ)
            (σ : Fin A → Dat L q → Fin 4),
            (A : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) ∧
            (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) ∧
            (∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ) ∧
            (∀ l, ‖cc l‖ ≤ cs ∧ |ω l| ≤ ωs) ∧
            SolvesResidual cc ω (fun l => pauliString (σ l)) p
              (fun s => (suzuki (colorHam col) p s)ᴴ * evol (Ham h) s) := by
  set l := stages c (p/2-1) with hl
  set Θ := Theta l with hΘdef
  have hΘ1 : 1 ≤ Θ := one_le_Theta l
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ1
  set ρ0 := ⌊R⌋₊ with hρ0
  set B : ℕ := ((terms l).map fun t => NZ D q ρ0 * Len D ρ0 t.2.1.length ρ0).sum with hB
  set Ws : ℝ := ((terms l).map fun t => Om D ρ0 Θ t.2.1.length ρ0).sum with hWs
  refine ⟨B, B, ρ0 + l.length * ρ0, Θ, max 1 Ws, hΘ1, le_max_left _ _,
    fun L h hh col hcol => ?_⟩
  have xa_ex : ∀ a : Summand h, ∃ y, y ∈ a.1.1 := fun a => summand_nonempty hh a
  choose xa hxa using xa_ex
  let init : ℝ × List (ℝ × Fin c) × Fin c → Summand h → Entry L q :=
    fun t a => ⟨xa a, ((t.1 * coef a : ℝ) : ℂ), 0, a.1.2⟩
  let block : ℝ × List (ℝ × Fin c) × Fin c → Summand h → List (Entry L q) :=
    fun t a => run (gatesOf col t.2.1) [init t a]
  set es : List (Entry L q) := (terms l).flatMap fun t => (cls col t.2.2).flatMap (block t)
    with hes
  have hblock : ∀ t ∈ terms l, ∀ a : Summand h,
      (block t a).length ≤ Len D ρ0 t.2.1.length ρ0 ∧
      ∀ e ∈ block t a, Good (xa a) (ball (xa a) (ρ0 + t.2.1.length * ρ0)) Θ
        (0 + Om D ρ0 Θ t.2.1.length ρ0) e := by
    intro t ht a
    obtain ⟨ht1, hsuf⟩ := terms_spec l t ht
    have hinit : ∀ e ∈ [init t a], Good (xa a) (ball (xa a) ρ0) Θ 0 e := by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun d hd => ?_, ?_, by simp [init]⟩
      · have : d.1 ∈ a.1.1 := by
          by_contra hc
          exact hd (a.2.1 d hc)
        exact summand_subset_ball hh a (xa a) (hxa a) this
      · change ‖((t.1 * coef a : ℝ) : ℂ)‖ ≤ Θ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |t.1| * |coef a| ≤ Θ * 1 :=
              mul_le_mul ht1 (summand_coeff_le hh a) (abs_nonneg _) hΘ0
          _ = Θ := mul_one _
    have := run_gates col hh hcol Θ Θ hΘ0 (xa a) t.2.1
      (fun g hg => abs_le_Theta l g (hsuf.subset hg)) ρ0 0 [init t a] hinit
    simpa only [List.length_singleton, one_mul] using this
  have hmem : ∀ e ∈ es, ‖e.c‖ ≤ Θ ∧ |e.ω| ≤ max 1 Ws ∧
      ∀ d : Dat L q, e.σ d ≠ 0 → l1dist e.x d.1 ≤ ρ0 + l.length * ρ0 := by
    intro e he
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    obtain ⟨a, _, he⟩ := List.mem_flatMap.mp he
    have G := (hblock t ht a).2 e he
    obtain ⟨_, hsuf⟩ := terms_spec l t ht
    refine ⟨G.2.2.1, ?_, fun d hd => ?_⟩
    · refine G.2.2.2.trans ?_
      rw [zero_add]
      refine le_trans ?_ (le_max_right _ _)
      refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      exact Om_nonneg _ _ _ hΘ0 _ _
    · have h1 := G.2.1 d hd
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rw [G.1]
      exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsuf.length_le) _)
  have hcount : ∀ y : Site L, es.countP (fun e => decide (e.x = y)) ≤ B := by
    intro y
    refine countP_flatMap_le _ _ _ _ fun t ht => ?_
    have h1 : ((cls col t.2.2).flatMap (block t)).countP (fun e => decide (e.x = y))
        ≤ ((cls col t.2.2).map fun a =>
            if y ∈ a.1.1 then Len D ρ0 t.2.1.length ρ0 else 0).sum := by
      refine countP_flatMap_le _ _ _ _ fun a _ => ?_
      split
      · exact List.countP_le_length.trans (hblock t ht a).1
      · rename_i hy
        rw [Nat.le_zero, List.countP_eq_zero]
        intro e he
        have G := (hblock t ht a).2 e he
        rw [decide_eq_true_eq, G.1]
        exact fun h => hy (h ▸ hxa a)
    refine h1.trans ?_
    rw [cls, Finset.sum_map_toList, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card ?_) (card_summands_at hh y))
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩
  have hlen : es.length ≤ B * ∏ j, L j := by
    rw [length_eq_sum_countP (fun e : Entry L q => e.x) es]
    refine (Finset.sum_le_sum fun y _ => hcount y).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Fintype.card_pi]
    simp
  refine ⟨es.length, fun i => es[i.1].x, fun i => es[i.1].c, fun i => es[i.1].ω,
    fun i => es[i.1].σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlen
  · intro y
    rw [card_fin_filter es (fun e => e.x = y)]
    exact hcount y
  · intro i d hd
    exact (hmem _ (List.getElem_mem i.2)).2.2 d hd
  · intro i
    exact ⟨(hmem _ (List.getElem_mem i.2)).1, (hmem _ (List.getElem_mem i.2)).2.1⟩
  set X := fun j => -(Complex.I • colorHam col j) with hX
  have hskew : ∀ j, star (X j) = -X j := fun j => star_X col j
  have hE : (fun s => (suzuki (colorHam col) p s)ᴴ * evol (Ham h) s)
      = fun s : ℝ => star (word X l s) * exp (s • ∑ j, X j) := by
    funext s
    have e1 : suzuki (colorHam col) p s = word X l s := suzuki_eq _ _ _
    have e2 : evol (Ham h) s = exp (s • ∑ j, X j) := by
      rw [evol_eq, hX, Finset.sum_neg_distrib, ← Finset.smul_sum, sum_color hh]
    rw [e1, e2, Matrix.star_eq_conjTranspose]
  set cc : Fin es.length → ℂ := fun i => es[i.1].c with hcc
  set om : Fin es.length → ℝ := fun i => es[i.1].ω with hom
  set P : Fin es.length → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
    fun i => pauliString es[i.1].σ with hPdef
  have hK : ∀ s : ℝ, tableGen cc om P s = Complex.I • Mgen X l s := by
    intro s
    have h1 : tableGen cc om P s = (es.map fun e => val e s).sum :=
      sum_fin_getElem es (fun e => val e s)
    rw [h1, hes, sum_map_flatMap, Mgen, List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [sum_map_flatMap, Function.comp, cls, Finset.sum_map_toList]
    have hXs : X t.2.2 = ∑ a ∈ Finset.univ.filter (fun a => col a = t.2.2), Ys a := by
      simp only [hX, Ys]
      rw [Finset.sum_neg_distrib, ← Finset.smul_sum, colorHam]
    have hconj : ∀ C : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ,
        conj X s t.2.1 C = conj Ys s (gatesOf col t.2.1) C := by
      intro C
      rw [conj_eq X hskew, conj_eq Ys star_Ys, word_gates col hcol]
    rw [hconj, hXs, conj_sum Ys star_Ys, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [block]
    rw [run_sum]
    have hv : ([init t a].map fun e => val e s).sum
        = (t.1 * coef a) • pauliString a.1.2 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val, init,
        Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      exact Complex.coe_smul _ _
    have hY : Ys a = (-(Complex.I * (coef a : ℂ))) • pauliString a.1.2 := by
      rw [Ys, summandMat, smul_smul, neg_smul]
      rfl
    have conj_csmul : ∀ (z : ℂ) (C : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
        conj Ys s (gatesOf col t.2.1) (z • C) = z • conj Ys s (gatesOf col t.2.1) C := by
      intro z C
      simp only [conj_eq Ys star_Ys, mul_smul_comm, smul_mul_assoc]
    rw [hv, hY, conj_smul Ys star_Ys, conj_csmul]
    generalize conj Ys s (gatesOf col t.2.1) (pauliString a.1.2) = Z
    rw [← Complex.coe_smul (t.1 * coef a), ← Complex.coe_smul t.1, smul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination (t.1 : ℂ) * (coef a : ℂ) * Complex.I_sq
  have hbeta : 0 ≤ beta col p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMb := (suzuki_order_data col hh p hp hp2).1
  have hKn : ∀ s : ℝ, ‖tableGen cc om P s‖ ≤ Cst l p * beta col p * |s| ^ p := by
    intro s
    rw [hK, norm_smul, Complex.norm_I, one_mul]
    exact hMb s
  -- vanishing Taylor coefficients
  set a : ℕ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
    fun n => ∑ i, (cc i * ((n ! : ℂ)⁻¹ * (Complex.I * (om i : ℂ)) ^ n)) • P i with ha
  have hrem : Ord p (fun s : ℝ => tableGen cc om P s - ∑ n ∈ Finset.range p, s ^ n • a n) := by
    have e : ∀ s : ℝ, tableGen cc om P s - ∑ n ∈ Finset.range p, s ^ n • a n
        = ∑ i, (exp (s • (Complex.I * (om i : ℂ))) - ∑ n ∈ Finset.range p,
            s ^ n • ((n ! : ℝ)⁻¹ • (Complex.I * (om i : ℂ)) ^ n)) • (cc i • P i) := by
      intro s
      simp only [sub_smul, Finset.sum_sub_distrib]
      congr 1
      · rw [tableGen]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← Complex.exp_eq_exp_ℂ, Complex.real_smul]
        congr 1
        rw [mul_comm (cc i)]
        congr 2
        ring
      · simp only [ha, Finset.smul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.coe_smul (s ^ n), smul_smul, smul_smul]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
    intro Rr
    have hj : ∀ i : Fin es.length, ∃ C : ℝ, ∀ s : ℝ, |s| ≤ Rr →
        ‖exp (s • (Complex.I * (om i : ℂ))) - ∑ n ∈ Finset.range p,
          s ^ n • ((n ! : ℝ)⁻¹ • (Complex.I * (om i : ℂ)) ^ n)‖ ≤ C * |s| ^ p :=
      fun i => exp_jet (A := ℂ) (Complex.I * (om i : ℂ)) p Rr
    choose C hC using hj
    refine ⟨∑ i, C i * ‖cc i • P i‖, fun s hs => ?_⟩
    dsimp only
    rw [e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC i s hs) (norm_nonneg _)
  have ha0 : ∀ n < p, a n = 0 := by
    refine poly_zero p a ?_
    have hKo : Ord p (fun s : ℝ => tableGen cc om P s) :=
      fun Rr => ⟨_, fun s _ => hKn s⟩
    refine (hKo.sub hrem).congr fun s => ?_
    abel
  have hser : ∀ s : ℝ, HasSum (fun n : ℕ => ∑ i, (cc i * (Complex.I * (om i : ℂ)) ^ n /
      (n.factorial : ℂ) * (s : ℂ) ^ n) • P i) (tableGen cc om P s) := by
    intro s
    refine hasSum_sum fun i _ => ?_
    have h1 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * (om i : ℂ) * (s : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have h2 := (h1.mul_left (cc i)).smul_const (P i)
    have e : (fun n : ℕ => (cc i * ((Complex.I * (om i : ℂ) * (s : ℂ)) ^ n / (n ! : ℂ))) • P i)
        = fun n : ℕ => (cc i * (Complex.I * (om i : ℂ)) ^ n / (n.factorial : ℂ)
            * (s : ℂ) ^ n) • P i := by
      funext n
      congr 1
      rw [mul_pow]; ring
    rw [e] at h2
    exact h2
  have hzero : ∀ s : ℝ, ∑ n ∈ Finset.range p, ∑ i, (cc i * (Complex.I * (om i : ℂ)) ^ n /
      (n.factorial : ℂ) * (s : ℂ) ^ n) • P i = 0 := by
    intro s
    refine Finset.sum_eq_zero fun n hn => ?_
    have e : ∑ i, (cc i * (Complex.I * (om i : ℂ)) ^ n / (n.factorial : ℂ) * (s : ℂ) ^ n) • P i
        = (s : ℂ) ^ n • a n := by
      rw [ha, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      ring
    rw [e, ha0 n (Finset.mem_range.mp hn), smul_zero]
  rw [hE]
  have hu0 : word X l 0 = 1 := by
    unfold word
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
    simp [exp_zero]
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · simp [hu0, exp_zero]
  · have hd := hasDerivAt_err X hskew l s
    refine hd.congr_deriv ?_
    change _ = -(Complex.I • (tableGen cc om P s * (star (word X l s) * exp (s • ∑ j, X j))))
    rw [hK, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := (hasSum_nat_add_iff' p).mpr (hser s)
    rw [hzero s, sub_zero] at this
    exact this

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_7 := @OptLocalHamSim.chk_lemma_7
