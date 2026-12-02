-- Prove2me | solution 1 for CodeSW.gap_mixing_upper
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:14:18.857273+00:00
-- url     : https://prove2.me/submissions/3b5471ec-45cf-4d4c-810f-cfd8a0f47621

import Mathlib
import Definitions.hex_61.hex_6a.Def_mm_spectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
open Matrix

set_option linter.unusedSectionVars false

namespace CodeSW.Dev.Spec
open MarkovMixing

variable {X : Type*} [Fintype X] [DecidableEq X]

def ip (π f g : X → ℝ) : ℝ := ∑ x, π x * f x * g x

lemma ip_comm (π f g : X → ℝ) : ip π f g = ip π g f := by
  unfold ip; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma ip_add_right (π f g k : X → ℝ) : ip π f (g + k) = ip π f g + ip π f k := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_smul_right (π f g : X → ℝ) (t : ℝ) : ip π f (t • g) = t * ip π f g := by
  unfold ip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_add_left (π f g k : X → ℝ) : ip π (f + g) k = ip π f k + ip π g k := by
  rw [ip_comm, ip_add_right, ip_comm π k f, ip_comm π k g]

lemma ip_smul_left (π f g : X → ℝ) (t : ℝ) : ip π (t • f) g = t * ip π f g := by
  rw [ip_comm, ip_smul_right, ip_comm]

lemma ip_symm {P : Matrix X X ℝ} {π : X → ℝ} (hrev : DetailedBalance P π) (f g : X → ℝ) :
    ip π f (P *ᵥ g) = ip π (P *ᵥ f) g := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  have := hrev y x
  calc π x * f x * (P x y * g y) = (π x * P x y) * f x * g y := by ring
    _ = (π y * P y x) * f x * g y := by rw [hrev x y]
    _ = π y * (P y x * f x) * g y := by ring

lemma mulVec_one {P : Matrix X X ℝ} (hP : IsStochastic P) : P *ᵥ (fun _ => (1:ℝ)) = fun _ => 1 := by
  ext x; simp [Matrix.mulVec, dotProduct, hP.2 x]


def Mz (π f : X → ℝ) : Prop := ∑ x, π x * f x = 0

lemma ip_one (π f : X → ℝ) : ip π f (fun _ => 1) = ∑ x, π x * f x := by
  unfold ip; simp

lemma mz_mulVec {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hrev : DetailedBalance P π)
    {f : X → ℝ} (hf : Mz π f) : Mz π (P *ᵥ f) := by
  unfold Mz at hf ⊢
  rw [← ip_one π (P *ᵥ f)]
  have := ip_symm hrev f (fun _ => 1)
  rw [mulVec_one hP, ip_one] at this
  rw [← this]; exact hf

lemma ip_sub_left (π f g k : X → ℝ) : ip π (f - g) k = ip π f k - ip π g k := by
  unfold ip; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_self_nonneg {π : X → ℝ} (hpos : ∀ x, 0 < π x) (f : X → ℝ) : 0 ≤ ip π f f := by
  unfold ip; exact Finset.sum_nonneg (fun x _ => by nlinarith [hpos x, sq_nonneg (f x), mul_nonneg (hpos x).le (sq_nonneg (f x))])

lemma eq_zero_of_ip_self {π : X → ℝ} (hpos : ∀ x, 0 < π x) {f : X → ℝ} (h : ip π f f = 0) :
    f = 0 := by
  unfold ip at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
    nlinarith [hpos x, mul_nonneg (hpos x).le (sq_nonneg (f x))])).mp h
  ext x
  have := h2 x (Finset.mem_univ x)
  have : π x * (f x * f x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hpos x).ne'
  · simpa using h

def Sph (π : X → ℝ) : Set (X → ℝ) := {f | Mz π f ∧ ip π f f = 1}

lemma Sph_compact {π : X → ℝ} (hpos : ∀ x, 0 < π x) : IsCompact (Sph π) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {f : X → ℝ | Mz π f} := by
      unfold Mz; exact isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {f : X → ℝ | ip π f f = 1} := by
      unfold ip; exact isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X → ℝ)]
    refine ⟨1 + ∑ x, (π x)⁻¹, fun f hf => ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg (fun x _ => (inv_pos.mpr (hpos x)).le)))]
    intro x
    have hx : π x * (f x * f x) ≤ 1 := by
      have := Finset.single_le_sum (f := fun x => π x * f x * f x)
        (fun x _ => by nlinarith [mul_nonneg (hpos x).le (sq_nonneg (f x))]) (Finset.mem_univ x)
      have h3 : ip π f f = 1 := hf.2
      unfold ip at h3
      linarith [this, mul_assoc (π x) (f x) (f x)]
    have hx2 : f x * f x ≤ (π x)⁻¹ := by
      calc f x * f x = (π x)⁻¹ * (π x * (f x * f x)) := by field_simp [(hpos x).ne']
        _ ≤ (π x)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 (hpos x).le)
        _ = (π x)⁻¹ := by ring
    have hinv : (π x)⁻¹ ≤ ∑ x, (π x)⁻¹ :=
      Finset.single_le_sum (f := fun x => (π x)⁻¹) (fun x _ => (inv_pos.mpr (hpos x)).le) (Finset.mem_univ x)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f x), abs_nonneg (f x), sq_nonneg (|f x| - 1)]


lemma exists_unit {π : X → ℝ} (hpos : ∀ x, 0 < π x) {g : X → ℝ} (hg : Mz π g)
    (hne : 0 < ip π g g) : (1 / Real.sqrt (ip π g g)) • g ∈ Sph π := by
  refine ⟨?_, ?_⟩
  · unfold Mz at *
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ x, π x * (1 / Real.sqrt (ip π g g) * g x) = 1 / Real.sqrt (ip π g g) * ∑ x, π x * g x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this, hg, mul_zero]
  · rw [ip_smul_left, ip_smul_right]
    have := Real.sq_sqrt hne.le
    have hs : 0 < Real.sqrt (ip π g g) := Real.sqrt_pos.mpr hne
    field_simp
    linarith

lemma exists_Mz_ne {π : X → ℝ} [Nontrivial X] (hpos : ∀ x, 0 < π x) :
    ∃ g : X → ℝ, Mz π g ∧ 0 < ip π g g := by
  obtain ⟨x0, x1, hne⟩ := exists_pair_ne X
  refine ⟨fun x => (if x = x0 then (π x0)⁻¹ else 0) - (if x = x1 then (π x1)⁻¹ else 0), ?_, ?_⟩
  · unfold Mz
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_inv_cancel₀ (hpos x0).ne', mul_inv_cancel₀ (hpos x1).ne']; ring
  · by_contra hcon
    have h0 : ip π _ _ = 0 := le_antisymm (not_lt.mp hcon) (ip_self_nonneg hpos _)
    have := congrFun (eq_zero_of_ip_self hpos h0) x0
    simp [hne, (inv_pos.mpr (hpos x0)).ne'] at this


end CodeSW.Dev.Spec
end

section
open Matrix

namespace CodeSW.Dev.GapA
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem stoch_pow {P : Matrix X X ℝ} (hP : IsStochastic P) (t : ℕ) : IsStochastic (P ^ t) := by
  induction t with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (ih.1 x z) (hP.1 z y))
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have : ∀ z, ∑ y, (P ^ n) x z * P z y = (P ^ n) x z := by
        intro z; rw [← Finset.mul_sum, hP.2 z, mul_one]
      simp_rw [this]
      exact ih.2 x

theorem stat_pow {P : Matrix X X ℝ} {π : X → ℝ} (hπ : IsStationary P π) (t : ℕ) :
    Matrix.vecMul π (P ^ t) = π := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ.2]

theorem pow_mulVec_eigen {P : Matrix X X ℝ} {f : X → ℝ} {c : ℝ} (hf : P *ᵥ f = c • f) (t : ℕ) :
    (P ^ t) *ᵥ f = (c ^ t) • f := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hf, smul_smul, pow_succ]

theorem A1 {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hirr : MarkovMixing.Irreducible P)
    (hπ : IsStationary P π) : ∀ x, 0 < π x := by
  have h0 : ∃ x0, 0 < π x0 := by
    by_contra hc
    push_neg at hc
    have : ∑ x, π x = 0 :=
      Finset.sum_eq_zero (fun x _ => le_antisymm (hc x) (hπ.1.1 x))
    have h1 := hπ.1.2
    linarith
  obtain ⟨x0, hx0⟩ := h0
  intro y
  obtain ⟨t, ht⟩ := hirr x0 y
  have := congrFun (stat_pow hπ t) y
  rw [← this]
  simp only [Matrix.vecMul, dotProduct]
  calc 0 < π x0 * (P ^ t) x0 y := mul_pos hx0 ht
    _ ≤ _ := Finset.single_le_sum (f := fun x => π x * (P ^ t) x y)
        (fun x _ => mul_nonneg (hπ.1.1 x) ((stoch_pow hP t).1 x y)) (Finset.mem_univ x0)

theorem A2 {P : Matrix X X ℝ} (hP : IsStochastic P) (hirr : MarkovMixing.Irreducible P) {h : X → ℝ}
    (hh : P *ᵥ h = h) : ∃ m : ℝ, h = fun _ => m := by
  rcases isEmpty_or_nonempty X with hE | hN
  · exact ⟨0, funext fun x => (hE.false x).elim⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  refine ⟨h x, funext fun y => ?_⟩
  obtain ⟨t, ht⟩ := hirr x y
  have hc : (P ^ t) *ᵥ h = (1 : ℝ) ^ t • h := pow_mulVec_eigen (c := 1) (by simpa using hh) t
  simp only [one_pow, one_smul] at hc
  have hx' := congrFun hc x
  simp only [Matrix.mulVec, dotProduct] at hx'
  have hS := (stoch_pow hP t).2 x
  have hsum : ∑ z, (P ^ t) x z * (h x - h z) = 0 := by
    have : ∑ z, (P ^ t) x z * (h x - h z) = h x * ∑ z, (P ^ t) x z - ∑ z, (P ^ t) x z * h z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this, hS, hx']; ring
  have hnn : ∀ z ∈ Finset.univ, 0 ≤ (P ^ t) x z * (h x - h z) :=
    fun z _ => mul_nonneg ((stoch_pow hP t).1 x z) (sub_nonneg.2 (hx z (Finset.mem_univ z)))
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum y (Finset.mem_univ y)
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 ht.ne'
  · linarith

theorem odd_return {P : Matrix X X ℝ} (x : X) (hap : period P x = 1) :
    ∃ t, Odd t ∧ 0 < (P ^ t) x x := by
  by_contra hc
  push_neg at hc
  have h2 : (2 : ℕ) ∈ {d : ℕ | ∀ t ∈ returnSet P x, d ∣ t} := by
    intro t ht
    by_contra hn
    have : Odd t := Nat.odd_iff.2 (by
      have := Nat.two_dvd_ne_zero.1 hn; exact this)
    exact absurd ht.2 (not_lt.2 (hc t this))
  unfold period at hap
  by_cases hne : (returnSet P x).Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    have hb : BddAbove {d : ℕ | ∀ t ∈ returnSet P x, d ∣ t} :=
      ⟨t0, fun d hd => Nat.le_of_dvd ht0.1 (hd t0 ht0)⟩
    have := le_csSup hb h2
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hnb : ¬ BddAbove {d : ℕ | ∀ t ∈ returnSet P x, d ∣ t} := by
      rintro ⟨b, hb⟩
      have : b + 1 ∈ {d : ℕ | ∀ t ∈ returnSet P x, d ∣ t} := by
        intro t ht; rw [hne] at ht; exact ht.elim
      have := hb this
      omega
    rw [Nat.sSup_of_not_bddAbove hnb] at hap
    exact absurd hap (by norm_num)

theorem A3 {P : Matrix X X ℝ} (hP : IsStochastic P) (hirr : MarkovMixing.Irreducible P) (hap : Aperiodic P)
    {f : X → ℝ} (hf : P *ᵥ f = (-1 : ℝ) • f) : f = 0 := by
  rcases isEmpty_or_nonempty X with hE | hN
  · exact funext fun x => (hE.false x).elim
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|) Finset.univ_nonempty
  by_contra hne
  have hfx : f x ≠ 0 := by
    intro h0
    apply hne
    funext y
    have := hx y (Finset.mem_univ y)
    simp [h0] at this
    simpa using this
  obtain ⟨t, hodd, ht⟩ := odd_return x (hap x)
  have hc := pow_mulVec_eigen hf t
  rw [hodd.neg_one_pow] at hc
  have hx' := congrFun hc x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx'
  have hS := (stoch_pow hP t).2 x
  have hsum : ∑ z, (P ^ t) x z * (f z + f x) * f x = 0 := by
    have : ∑ z, (P ^ t) x z * (f z + f x) * f x
        = (∑ z, (P ^ t) x z * f z + f x * ∑ z, (P ^ t) x z) * f x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this, hS, hx']; ring
  have hnn : ∀ z ∈ Finset.univ, 0 ≤ (P ^ t) x z * (f z + f x) * f x := by
    intro z _
    have h1 : -(|f x| * |f x|) ≤ f z * f x := by
      have a := neg_abs_le (f z * f x)
      rw [abs_mul] at a
      have b : |f z| * |f x| ≤ |f x| * |f x| :=
        mul_le_mul_of_nonneg_right (hx z (Finset.mem_univ z)) (abs_nonneg _)
      linarith
    rw [abs_mul_abs_self] at h1
    have : 0 ≤ (f z + f x) * f x := by nlinarith
    rw [mul_assoc]
    exact mul_nonneg ((stoch_pow hP t).1 x z) this
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum x (Finset.mem_univ x)
  have h3 : 0 < (P ^ t) x x * (f x + f x) * f x := by
    have : (P ^ t) x x * (f x + f x) * f x = (P ^ t) x x * (2 * (f x * f x)) := by ring
    rw [this]
    exact mul_pos ht (by have := mul_self_pos.2 hfx; linarith)
  linarith

theorem A4 {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hπ : IsStationary P π)
    (f : X → ℝ) : ip π (P *ᵥ f) (P *ᵥ f) ≤ ip π f f := by
  have key : ∀ x, (P *ᵥ f) x * (P *ᵥ f) x ≤ ∑ y, P x y * (f y * f y) := by
    intro x
    set m := (P *ᵥ f) x with hm
    have hm' : m = ∑ y, P x y * f y := by simp [hm, Matrix.mulVec, dotProduct]
    have h0 : 0 ≤ ∑ y, P x y * (f y - m) ^ 2 :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (hP.1 x y) (sq_nonneg _))
    have : ∑ y, P x y * (f y - m) ^ 2
        = ∑ y, P x y * (f y * f y) - 2 * m * ∑ y, P x y * f y + m ^ 2 * ∑ y, P x y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, ← hm', hP.2 x] at h0
    nlinarith
  unfold ip
  calc ∑ x, π x * (P *ᵥ f) x * (P *ᵥ f) x
      = ∑ x, π x * ((P *ᵥ f) x * (P *ᵥ f) x) := Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ ∑ x, π x * ∑ y, P x y * (f y * f y) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hπ.1.1 x))
    _ = ∑ y, (∑ x, π x * P x y) * (f y * f y) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun x _ => by ring))
    _ = ∑ y, π y * f y * f y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have := congrFun hπ.2 y
        simp only [Matrix.vecMul, dotProduct] at this
        rw [this]; ring

end CodeSW.Dev.GapA
end

section
open Matrix

namespace CodeSW.Dev.GapB
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem B [Nontrivial X] {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P)
    (hpos : ∀ x, 0 < π x) (hrev : DetailedBalance P π)
    (hharm : ∀ h : X → ℝ, P *ᵥ h = h → ∃ m : ℝ, h = fun _ => m) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∀ f, Mz π f → ip π (P *ᵥ f) (P *ᵥ f) ≤ ρ ^ 2 * ip π f f) ∧
      ∃ f : X → ℝ, f ≠ 0 ∧ Mz π f ∧ (P *ᵥ f = ρ • f ∨ P *ᵥ f = (-ρ) • f) := by
  obtain ⟨g0, hg0, hg0pos⟩ := exists_Mz_ne (π := π) hpos
  have hne : (Sph π).Nonempty := ⟨_, exists_unit hpos hg0 hg0pos⟩
  let N : (X → ℝ) → ℝ := fun f => ip π (P *ᵥ f) (P *ᵥ f)
  have hcont : Continuous N := by
    simp only [N]; unfold ip Matrix.mulVec dotProduct; fun_prop
  obtain ⟨f0, hf0S, hmax⟩ := (Sph_compact hpos).exists_isMaxOn hne hcont.continuousOn
  set mu := N f0 with hmu
  have hf0 : Mz π f0 := hf0S.1
  have hf0n : ip π f0 f0 = 1 := hf0S.2
  have hmu0 : 0 ≤ mu := ip_self_nonneg hpos _
  have hmz_add : ∀ (a b : X → ℝ) (t : ℝ), Mz π a → Mz π b → Mz π (a + t • b) := by
    intro a b t ha hb
    unfold Mz at *
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have : ∑ x, π x * (t * b x) = t * ∑ x, π x * b x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this, ha, hb]; ring
  have hray : ∀ g, Mz π g → N g ≤ mu * ip π g g := by
    intro g hg
    by_cases h0 : ip π g g = 0
    · have := eq_zero_of_ip_self hpos h0
      subst this; simp [N, ip]
    · have hN : 0 < ip π g g := lt_of_le_of_ne (ip_self_nonneg hpos g) (Ne.symm h0)
      have hmem := exists_unit hpos hg hN
      have h1 := hmax hmem
      simp only [Set.mem_setOf_eq] at h1
      have hs : 0 < Real.sqrt (ip π g g) := Real.sqrt_pos.mpr hN
      have hsq := Real.sq_sqrt hN.le
      have : N ((1 / Real.sqrt (ip π g g)) • g) = (1 / ip π g g) * N g := by
        simp only [N]
        rw [Matrix.mulVec_smul, ip_smul_left, ip_smul_right]
        field_simp
        rw [hsq]; ring
      rw [this] at h1
      have h2 : (1 / ip π g g) * N g ≤ mu := h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN] at h2
      linarith
  have hb : ∀ g, Mz π g → ip π (mu • f0 - P *ᵥ (P *ᵥ f0)) g = 0 := by
    intro g hg
    set b := ip π (mu • f0 - P *ᵥ (P *ᵥ f0)) g with hbdef
    set Qg := mu * ip π g g - N g with hQg
    have hQnn : 0 ≤ Qg := by have := hray g hg; linarith
    have key : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * Qg := by
      intro t
      have h1 := hray _ (hmz_add _ _ t hf0 hg)
      simp only [N, Matrix.mulVec_add, Matrix.mulVec_smul, ip_add_left, ip_add_right, ip_smul_left,
        ip_smul_right] at h1
      have hc : ip π (P *ᵥ g) (P *ᵥ f0) = ip π (P *ᵥ f0) (P *ᵥ g) := ip_comm _ _ _
      have hc2 : ip π g f0 = ip π f0 g := ip_comm π g f0
      have hbexp : b = mu * ip π f0 g - ip π (P *ᵥ f0) (P *ᵥ g) := by
        rw [hbdef, ip_sub_left, ip_smul_left, ← ip_symm hrev (P *ᵥ f0) g]
      rw [hbexp]
      simp only [hQg, N]
      rw [hc, hc2, hf0n] at h1
      have hm : ip π (P *ᵥ f0) (P *ᵥ f0) = mu := rfl
      rw [hm] at h1
      nlinarith [h1]
    by_contra hb0
    have hQ1 : 0 < Qg + 1 := by linarith
    have := key (-b / (Qg + 1))
    have e : 2 * (-b / (Qg + 1)) * b + (-b / (Qg + 1)) ^ 2 * Qg = -(b ^ 2 * (Qg + 2)) / (Qg + 1) ^ 2 := by
      field_simp; ring
    rw [e] at this
    have : 0 < b ^ 2 * (Qg + 2) / (Qg + 1) ^ 2 := by
      have : 0 < b ^ 2 := by positivity
      positivity
    have h3 : -(b ^ 2 * (Qg + 2)) / (Qg + 1) ^ 2 = -(b ^ 2 * (Qg + 2) / (Qg + 1) ^ 2) := neg_div _ _
    linarith
  have hmzs : ∀ (a b : X → ℝ) (t : ℝ), Mz π a → Mz π b → Mz π (a - t • b) := by
    intro a b t ha hb
    have := hmz_add a b (-t) ha hb
    simpa [sub_eq_add_neg, neg_smul] using this
  have hPP : P *ᵥ (P *ᵥ f0) = mu • f0 := by
    have hwmz : Mz π (mu • f0 - P *ᵥ (P *ᵥ f0)) :=
      hmzs _ _ 1 (by simpa using (hmz_add 0 f0 mu (by simp [Mz]) hf0))
        (by simpa using mz_mulVec hP hrev (mz_mulVec hP hrev hf0)) |> fun h => by
        simpa [sub_eq_add_neg] using h
    have := eq_zero_of_ip_self hpos (hb _ hwmz)
    exact (sub_eq_zero.mp this).symm
  have hf0ne : f0 ≠ 0 := by
    intro h; rw [h] at hf0n; simp [ip] at hf0n
  have hrho : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu0
  refine ⟨Real.sqrt mu, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro f hf
    have := hray f hf
    rw [hrho]; exact this
  · set ρ := Real.sqrt mu with hρ
    set g := P *ᵥ f0 + ρ • f0 with hg
    have hPg : P *ᵥ g = ρ • g := by
      rw [hg, Matrix.mulVec_add, Matrix.mulVec_smul, hPP, smul_add, smul_smul, ← hrho]
      rw [add_comm, sq]
    by_cases hg0 : g = 0
    · refine ⟨f0, hf0ne, hf0, Or.inr ?_⟩
      have : P *ᵥ f0 = -(ρ • f0) := eq_neg_of_add_eq_zero_left hg0
      rw [this, neg_smul]
    · refine ⟨g, hg0, ?_, Or.inl hPg⟩
      have h1 := mz_mulVec hP hrev hf0
      have := hmz_add _ _ ρ h1 hf0
      simpa [hg] using this

end CodeSW.Dev.GapB
end

section
open Matrix

namespace CodeSW.Dev.GapC
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma pow_rowsum {P : Matrix X X ℝ} (hP : IsStochastic P) (t : ℕ) (x : X) :
    ∑ y, (P ^ t) x y = 1 := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.2, mul_one]
    exact ih x

lemma pow_db {P : Matrix X X ℝ} {π : X → ℝ} (hrev : DetailedBalance P π) (t : ℕ) :
    DetailedBalance (P ^ t) π := by
  induction t with
  | zero =>
    intro x y; simp only [pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro x y
    calc π x * (P ^ (n + 1)) x y = ∑ z, π x * ((P ^ n) x z * P z y) := by
          rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ z, π y * (P y z * (P ^ n) z x) := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          have h1 := ih x z
          have h2 := hrev z y
          calc π x * ((P ^ n) x z * P z y) = (π x * (P ^ n) x z) * P z y := by ring
            _ = (π z * (P ^ n) z x) * P z y := by rw [h1]
            _ = (π z * P z y) * (P ^ n) z x := by ring
            _ = (π y * P y z) * (P ^ n) z x := by rw [h2]
            _ = π y * (P y z * (P ^ n) z x) := by ring
      _ = π y * (P ^ (n + 1)) y x := by
          rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]

lemma abs_sum_le_half (u : X → ℝ) (hu : ∑ y, u y = 0) (A : Finset X) :
    2 * |∑ y ∈ A, u y| ≤ ∑ y, |u y| := by
  have h1 : ∑ y ∈ Aᶜ, u y + ∑ y ∈ A, u y = ∑ y, u y := Finset.sum_compl_add_sum A u
  have h2 : ∑ y ∈ Aᶜ, |u y| + ∑ y ∈ A, |u y| = ∑ y, |u y| := Finset.sum_compl_add_sum A (fun y => |u y|)
  have h3 : |∑ y ∈ A, u y| ≤ ∑ y ∈ A, |u y| := Finset.abs_sum_le_sum_abs _ _
  have h4 : |∑ y ∈ Aᶜ, u y| ≤ ∑ y ∈ Aᶜ, |u y| := Finset.abs_sum_le_sum_abs _ _
  have h5 : ∑ y ∈ Aᶜ, u y = -∑ y ∈ A, u y := by linarith
  rw [h5, abs_neg] at h4
  linarith

lemma cs_weighted (π d : X → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    (∑ y, π y * |d y|) ^ 2 ≤ ∑ y, π y * (d y * d y) := by
  set m := ∑ y, π y * |d y| with hm
  have h : 0 ≤ ∑ y, π y * (|d y| - m) ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hπ0 y) (sq_nonneg _))
  have e : ∑ y, π y * (|d y| - m) ^ 2 = ∑ y, π y * (d y * d y) - 2 * m * m + m ^ 2 * 1 := by
    have : ∀ y, π y * (|d y| - m) ^ 2 = π y * (d y * d y) - 2 * m * (π y * |d y|) + m ^ 2 * π y := by
      intro y
      have h1 := abs_mul_abs_self (d y)
      have e : (|d y| - m) ^ 2 = d y * d y - 2 * m * |d y| + m ^ 2 := by nlinarith [h1]
      rw [e]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ1, ← hm]
  nlinarith [e, h]

lemma decay {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (ρ : ℝ) (hB : ∀ f, Mz π f → ip π (P *ᵥ f) (P *ᵥ f) ≤ ρ ^ 2 * ip π f f)
    (t : ℕ) (g : X → ℝ) (hg : Mz π g) :
    Mz π ((P ^ t) *ᵥ g) ∧ ip π ((P ^ t) *ᵥ g) ((P ^ t) *ᵥ g) ≤ (ρ ^ 2) ^ t * ip π g g := by
  induction t with
  | zero => simp [hg]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : (P ^ (n + 1)) *ᵥ g = P *ᵥ ((P ^ n) *ᵥ g) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [e]
    refine ⟨mz_mulVec hP hrev ih1, ?_⟩
    have h1 := hB _ ih1
    have h2 := mul_le_mul_of_nonneg_left ih2 (sq_nonneg ρ)
    calc _ ≤ ρ ^ 2 * ip π ((P ^ n) *ᵥ g) ((P ^ n) *ᵥ g) := h1
      _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ n * ip π g g) := h2
      _ = (ρ ^ 2) ^ (n + 1) * ip π g g := by rw [pow_succ']; ring


lemma tv_bound {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hπ : IsStationary P π)
    (hpos : ∀ x, 0 < π x) (hrev : DetailedBalance P π) (ρ : ℝ)
    (hB : ∀ f, Mz π f → ip π (P *ᵥ f) (P *ᵥ f) ≤ ρ ^ 2 * ip π f f) (x : X) (t : ℕ)
    (A : Finset X) :
    (2 * |∑ y ∈ A, ((P ^ t) x y - π y)|) ^ 2 ≤ (ρ ^ 2) ^ t * (π x)⁻¹ := by
  have hπ1 : ∑ y, π y = 1 := hπ.1.2
  set g : X → ℝ := fun z => (if z = x then (π x)⁻¹ else 0) - 1 with hg
  have hgz : Mz π g := by
    unfold Mz
    simp only [hg, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_one, hπ1]
    rw [mul_inv_cancel₀ (hpos x).ne']; ring
  have hgg : ip π g g ≤ (π x)⁻¹ := by
    have e : ∀ z, π z * g z * g z = π z * (if z = x then (π x)⁻¹ * (π x)⁻¹ else 0)
        - 2 * (π z * (if z = x then (π x)⁻¹ else 0)) + π z := by
      intro z; simp only [hg]; split_ifs <;> ring
    unfold ip
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hπ1]
    have h1 : π x * ((π x)⁻¹ * (π x)⁻¹) = (π x)⁻¹ := by field_simp [(hpos x).ne']
    have h2 : π x * (π x)⁻¹ = 1 := mul_inv_cancel₀ (hpos x).ne'
    rw [h1, h2]; linarith
  obtain ⟨hdz, hdd⟩ := decay hP hrev ρ hB t g hgz
  set d := (P ^ t) *ᵥ g with hd
  have hdy : ∀ y, π y * d y = (P ^ t) x y - π y := by
    intro y
    have e1 : d y = (P ^ t) y x * (π x)⁻¹ - 1 := by
      simp only [hd, hg, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, pow_rowsum hP t y]
    rw [e1]
    have := pow_db hrev t y x
    field_simp [(hpos x).ne']
    linarith [this]
  have hu : ∑ y, ((P ^ t) x y - π y) = 0 := by
    rw [Finset.sum_sub_distrib, pow_rowsum hP t x, hπ1]; ring
  have h1 := abs_sum_le_half _ hu A
  have habs : ∑ y, |(P ^ t) x y - π y| = ∑ y, π y * |d y| := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← hdy y, abs_mul, abs_of_pos (hpos y)]
  rw [habs] at h1
  have h2 := cs_weighted π d (fun y => (hpos y).le) hπ1
  have h3 : (2 * |∑ y ∈ A, ((P ^ t) x y - π y)|) ^ 2 ≤ (∑ y, π y * |d y|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h4 : ∑ y, π y * (d y * d y) = ip π d d := by
    unfold ip; exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [h4] at h2
  have h5 : (ρ ^ 2) ^ t * ip π g g ≤ (ρ ^ 2) ^ t * (π x)⁻¹ :=
    mul_le_mul_of_nonneg_left hgg (pow_nonneg (sq_nonneg ρ) t)
  linarith

end CodeSW.Dev.GapC

namespace CodeSW
open CodeSW.Dev.GapC CodeSW.Dev.GapA CodeSW.Dev.GapB CodeSW.Dev.Spec in
theorem chk_gap_mixing_upper {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (hP : MarkovMixing.IsStochastic P) (hirr : MarkovMixing.Irreducible P)
    (hap : MarkovMixing.Aperiodic P) (p : Ω → ℝ) (hp : MarkovMixing.IsStationary P p)
    (hrev : MarkovMixing.DetailedBalance P p) (t : ℕ)
    (ht : Real.log (2 * Real.exp 1 / ⨅ S, p S) * MarkovMixing.relaxationTime P ≤ (t : ℝ)) :
    MarkovMixing.distStationary P p t ≤ 1 / (2 * Real.exp 1) := by
  have hπ1 : ∑ y, p y = 1 := hp.1.2
  have hpos := A1 hP hirr hp
  haveI : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  have hepos : 0 < 1 / (2 * Real.exp 1) := by positivity
  by_cases hsub : Subsingleton Ω
  · unfold MarkovMixing.distStationary
    refine ciSup_le (fun x => ?_)
    unfold MarkovMixing.tvDist
    refine ciSup_le (fun A => ?_)
    have h1 : ∀ y, (P ^ t) x y = 1 := fun y => by
      have := pow_rowsum hP t x
      rw [Fintype.sum_subsingleton _ y] at this; exact this
    have h2 : ∀ y, p y = 1 := fun y => by
      rw [Fintype.sum_subsingleton _ y] at hπ1; exact hπ1
    have h3 : ∑ y ∈ A, MarkovMixing.rowDist P t x y = ∑ y ∈ A, p y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      show (P ^ t) x y = p y
      rw [h1, h2]
    rw [h3, sub_self, abs_zero]; exact hepos.le
  · have : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp hsub
    have hharm : ∀ h : Ω → ℝ, P *ᵥ h = h → ∃ m : ℝ, h = fun _ => m := fun h hh => A2 hP hirr hh
    obtain ⟨ρ, hρ0, hB, f0, hf0ne, hf0z, hf0e⟩ := B hP hpos hrev hharm
    -- mean-zero harmonic functions vanish
    have hmzh : ∀ f : Ω → ℝ, Mz p f → P *ᵥ f = f → f = 0 := by
      intro f hf hh
      obtain ⟨m, hm⟩ := A2 hP hirr hh
      have : m = 0 := by
        have h2 : ∑ x, p x * f x = m := by
          rw [hm]; simp only; rw [← Finset.sum_mul, hπ1, one_mul]
        unfold Mz at hf; linarith
      rw [hm, this]; rfl
    -- eigenvectors for eigenvalue ≠ 1 are mean-zero
    have hmz : ∀ (lam : ℝ) (f : Ω → ℝ), P *ᵥ f = lam • f → lam ≠ 1 → Mz p f := by
      intro lam f hf hl
      have e := ip_symm hrev f (fun _ => 1)
      rw [mulVec_one hP, ip_one, hf, ip_smul_left, ip_one] at e
      unfold Mz
      have : (lam - 1) * ∑ x, p x * f x = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hl
      · exact h
    have hipos : ∀ f : Ω → ℝ, f ≠ 0 → 0 < ip p f f := fun f hf =>
      lt_of_le_of_ne (ip_self_nonneg hpos f) (fun h => hf (eq_zero_of_ip_self hpos h.symm))
    have hipe : ∀ (lam : ℝ) (f : Ω → ℝ), P *ᵥ f = lam • f →
        ip p (P *ᵥ f) (P *ᵥ f) = lam ^ 2 * ip p f f := by
      intro lam f hf
      rw [hf, ip_smul_left, ip_smul_right]; ring
    obtain ⟨lam, hlam_abs, hlam_eig, hlam_ne⟩ : ∃ lam : ℝ, |lam| = ρ ∧ P *ᵥ f0 = lam • f0 ∧ lam ≠ 1 := by
      rcases hf0e with he | he
      · refine ⟨ρ, abs_of_nonneg hρ0, he, ?_⟩
        intro h1; rw [h1, one_smul] at he
        exact hf0ne (hmzh f0 hf0z he)
      · refine ⟨-ρ, by rw [abs_neg, abs_of_nonneg hρ0], he, ?_⟩
        intro h1
        have : ρ = -1 := by linarith
        rw [h1, one_smul] at he
        exact hf0ne (hmzh f0 hf0z he)
    have hlstar : MarkovMixing.lambdaStar P = ρ := by
      unfold MarkovMixing.lambdaStar
      refine IsGreatest.csSup_eq ⟨⟨lam, ⟨f0, hf0ne, hlam_eig⟩, hlam_ne, hlam_abs.symm⟩, ?_⟩
      rintro r ⟨l, ⟨f, hfne, hf⟩, hl1, rfl⟩
      have h1 := hB f (hmz l f hf hl1)
      rw [hipe l f hf] at h1
      have h2 : l ^ 2 ≤ ρ ^ 2 := le_of_mul_le_mul_right h1 (hipos f hfne)
      exact abs_le_of_sq_le_sq' h2 hρ0 |>.2 |> fun h => by
        have := sq_le_sq.mp h2
        rwa [abs_of_nonneg hρ0] at this
    have hρle : ρ ≤ 1 := by
      have h1 := A4 hP hp f0
      rw [hipe lam f0 hlam_eig] at h1
      have h2 : lam ^ 2 ≤ 1 := by nlinarith [hipos f0 hf0ne]
      have := sq_le_sq.mp (show lam ^ 2 ≤ 1 ^ 2 by simpa using h2)
      rw [abs_one] at this; rw [← hlam_abs]; exact this
    have hρlt : ρ < 1 := by
      refine lt_of_le_of_ne hρle (fun h1 => ?_)
      have : lam = 1 ∨ lam = -1 := by
        rw [h1] at hlam_abs; exact abs_eq (by norm_num) |>.mp hlam_abs
      rcases this with h | h
      · exact hlam_ne h
      · rw [h] at hlam_eig
        exact hf0ne (A3 hP hirr hap hlam_eig)
    have hrel : MarkovMixing.relaxationTime P = (1 - ρ)⁻¹ := by
      unfold MarkovMixing.relaxationTime MarkovMixing.absSpectralGap; rw [hlstar]
    rw [hrel] at ht
    obtain ⟨x0, hx0⟩ := Finite.exists_min p
    have hinf : (⨅ S, p S) = p x0 :=
      le_antisymm (ciInf_le (Set.finite_range p).bddBelow x0) (le_ciInf hx0)
    rw [hinf] at ht
    have hpm1 : p x0 ≤ 1 := by
      rw [← hπ1]
      exact Finset.single_le_sum (f := p) (fun x _ => (hpos x).le) (Finset.mem_univ x0)
    have hΔ : 0 < 1 - ρ := by linarith
    have ha : Real.log (2 * Real.exp 1 / p x0) ≤ t * (1 - ρ) := by
      have := mul_le_mul_of_nonneg_right ht hΔ.le
      rwa [mul_assoc, inv_mul_cancel₀ hΔ.ne', mul_one] at this
    have hρt : ρ ^ t ≤ p x0 / (2 * Real.exp 1) := by
      have h1 : ρ ≤ Real.exp (-(1 - ρ)) := by linarith [Real.add_one_le_exp (-(1 - ρ))]
      have h2 : ρ ^ t ≤ Real.exp (-(1 - ρ)) ^ t := pow_le_pow_left₀ hρ0 h1 t
      rw [← Real.exp_nat_mul] at h2
      have h3 : Real.exp (t * -(1 - ρ)) ≤ Real.exp (-(Real.log (2 * Real.exp 1 / p x0))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by have := hpos x0; positivity)] at h3
      calc ρ ^ t ≤ _ := h2
        _ ≤ _ := h3
        _ = p x0 / (2 * Real.exp 1) := by field_simp
    unfold MarkovMixing.distStationary
    refine ciSup_le (fun x => ?_)
    unfold MarkovMixing.tvDist
    refine ciSup_le (fun A => ?_)
    have key := tv_bound hP hp hpos hrev ρ hB x t A
    have hsum : ∑ y ∈ A, MarkovMixing.rowDist P t x y - ∑ y ∈ A, p y =
        ∑ y ∈ A, ((P ^ t) x y - p y) := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hsum]
    set Sm := |∑ y ∈ A, ((P ^ t) x y - p y)| with hSm
    have hpx : p x0 ≤ p x := hx0 x
    have hp0 := hpos x0
    have hbound : (2 * Sm) ^ 2 ≤ (1 / (2 * Real.exp 1)) ^ 2 := by
      refine key.trans ?_
      have h1 : (p x)⁻¹ ≤ (p x0)⁻¹ := inv_anti₀ hp0 hpx
      have h2 : (ρ ^ 2) ^ t = (ρ ^ t) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h3 : (ρ ^ t) ^ 2 ≤ (p x0 / (2 * Real.exp 1)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hρ0 t) hρt 2
      calc (ρ ^ 2) ^ t * (p x)⁻¹ ≤ (p x0 / (2 * Real.exp 1)) ^ 2 * (p x0)⁻¹ := by
            rw [h2]
            exact mul_le_mul h3 h1 (inv_nonneg.2 (hpos x).le) (by positivity)
        _ = p x0 * (1 / (2 * Real.exp 1)) ^ 2 := by field_simp
        _ ≤ 1 * (1 / (2 * Real.exp 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpm1 (by positivity)
        _ = _ := one_mul _
    have := (pow_le_pow_iff_left₀ (by positivity) hepos.le (two_ne_zero)).mp hbound
    have hSm0 : 0 ≤ Sm := abs_nonneg _
    linarith

end CodeSW
end

theorem solution : type_of% @CodeSW.chk_gap_mixing_upper := @CodeSW.chk_gap_mixing_upper
