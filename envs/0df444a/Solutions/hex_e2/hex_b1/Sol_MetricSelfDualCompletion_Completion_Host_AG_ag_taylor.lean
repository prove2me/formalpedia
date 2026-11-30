-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_taylor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:50:06.41429+00:00
-- url     : https://prove2.me/submissions/c8f83dc8-bbdd-4c0b-a559-0018b85c77ba

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Theorems.hex_2e.hex_e0.Thm_MetricSelfDualCompletion_Completion_Host_AG_ser_spec
open scoped WithZero
open Polynomial
namespace TaylorGen
theorem arch (a b : ℤᵐ⁰) (ha0 : a ≠ 0) (ha : a < 1) : ∃ n : ℕ, a ^ n * b ≤ 1 := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb]⟩
  have hl : WithZero.log a < 0 := by
    have := (WithZero.exp_log ha0).symm ▸ ha
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    exact this
  have h1 : ((WithZero.log b).toNat : ℤ) ≥ WithZero.log b := Int.self_le_toNat _
  have h2 : ((WithZero.log b).toNat : ℤ) ≥ 0 := by positivity
  generalize (WithZero.log b).toNat = n at h1 h2
  refine ⟨n, ?_⟩
  rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb, ← WithZero.exp_nsmul, ← WithZero.exp_add,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  rw [nsmul_eq_mul]
  nlinarith
section Val
variable {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰)
theorem val_one_of_sub_lt {a b : L} (h : v (a - b) < 1) (hb : v b = 1) : v a = 1 := by
  have : a = (a - b) + b := by ring
  rw [this, Valuation.map_add_eq_of_lt_right v (by rw [hb]; exact h), hb]
theorem val_const {k : Type*} [Field k] [Finite k] [Algebra k L] (c : k) (hc : c ≠ 0) :
    v (algebraMap k L c) = 1 := by
  have h1 := FiniteField.valuation_algebraMap_le_one v c
  have h2 := FiniteField.valuation_algebraMap_le_one v c⁻¹
  have h3 : v (algebraMap k L c) * v (algebraMap k L c⁻¹) = 1 := by
    rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
  apply le_antisymm h1
  by_contra hlt
  rw [not_le] at hlt
  have : v (algebraMap k L c) * v (algebraMap k L c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this
theorem pow_sub_lt {X D : L} (hX : v X ≤ 1) (hD : v D ≤ 1) (h : v (X - D) < 1) (n : ℕ) :
    v (X ^ n - D ^ n) < 1 := by
  rw [← Commute.geom_sum₂_mul (Commute.all X D) n, v.map_mul]
  have hs : v (∑ i ∈ Finset.range n, X ^ i * D ^ (n - 1 - i)) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [v.map_mul, v.map_pow, v.map_pow]
    exact mul_le_one' (pow_le_one' hX _) (pow_le_one' hD _)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hs) h
theorem sub_lt_of_lt {a b : L} (ha : v a < 1) (hb : v b < 1) : v (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub v a b) (max_lt ha hb)
theorem mul_sub_lt {a b α β : L} (ha : v (a - α) < 1) (hb : v (b - β) < 1) (hα : v α ≤ 1)
    (hb1 : v b ≤ 1) : v (a * b - α * β) < 1 := by
  have : a * b - α * β = (a - α) * b + α * (b - β) := by ring
  rw [this]
  apply Valuation.map_add_lt v
  · rw [v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hb1) ha
  · rw [v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hα) hb
end Val
section Step
variable {k K K' : Type*} [Field k] [Finite k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
theorem dec (e : K →ₐ[k] K') (A : Subalgebra k K) (y : K') (c : k) :
    ∀ g ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), ∃ r ∈ A,
      ∃ s ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), g = e r + (y - algebraMap k K' c) * s := by
  intro g hg
  have hyS : y ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}) :=
    Algebra.subset_adjoin (Or.inr rfl)
  have heS : ∀ a ∈ A, e a ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}) :=
    fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hzS : y - algebraMap k K' c ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}) :=
    sub_mem hyS (Subalgebra.algebraMap_mem _ c)
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, ha, rfl⟩ | hg
    · exact ⟨a, ha, 0, zero_mem _, by ring⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨algebraMap k K c, A.algebraMap_mem c, 1, one_mem _, by rw [e.commutes]; ring⟩
  | algebraMap r =>
    exact ⟨algebraMap k K r, A.algebraMap_mem r, 0, zero_mem _, by rw [e.commutes]; ring⟩
  | add g1 g2 _ _ ih1 ih2 =>
    obtain ⟨r1, hr1, s1, hs1, h1⟩ := ih1
    obtain ⟨r2, hr2, s2, hs2, h2⟩ := ih2
    exact ⟨r1 + r2, add_mem hr1 hr2, s1 + s2, add_mem hs1 hs2, by rw [h1, h2, map_add]; ring⟩
  | mul g1 g2 _ _ ih1 ih2 =>
    obtain ⟨r1, hr1, s1, hs1, h1⟩ := ih1
    obtain ⟨r2, hr2, s2, hs2, h2⟩ := ih2
    refine ⟨r1 * r2, mul_mem hr1 hr2,
      s1 * e r2 + e r1 * s2 + (y - algebraMap k K' c) * s1 * s2, ?_, by rw [h1, h2, map_mul]; ring⟩
    exact add_mem (add_mem (mul_mem hs1 (heS r2 hr2)) (mul_mem (heS r1 hr1) hs2))
      (mul_mem (mul_mem hzS hs1) hs2)
theorem adjoin_le_one (e : K →ₐ[k] K') (v : Valuation K' ℤᵐ⁰) (A : Subalgebra k K) (y : K')
    (hA : ∀ a ∈ A, v (e a) ≤ 1) (hy1 : v y ≤ 1) :
    ∀ g ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v g ≤ 1 := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, ha, rfl⟩ | hg
    · exact hA a ha
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact hy1
  | algebraMap r => exact FiniteField.valuation_algebraMap_le_one v r
  | add g1 g2 _ _ ih1 ih2 => exact Valuation.map_add_le v ih1 ih2
  | mul g1 g2 _ _ ih1 ih2 => rw [v.map_mul]; exact mul_le_one' ih1 ih2
end Step
section Key
variable {k K K' : Type*} [Field k] [Finite k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [CharP K' 2]
structure StepHyp (e : K →ₐ[k] K') (v : Valuation K' ℤᵐ⁰) (A : Subalgebra k K) (t x : K) (y : K')
    (c d : k) : Prop where
  hA : ∀ a ∈ A, v (e a) ≤ 1
  hC : ∀ f : K, v (e f) ≤ 1 → ∃ a ∈ A, ∃ b ∈ A, v (e b) = 1 ∧ b * f = a
  hD : ∀ r : K, v (e r) < 1 → v (e r) ≤ v (e t)
  htA : t ∈ A
  ht : v (e t) < 1
  ht0 : t ≠ 0
  hxA : x ∈ A
  hxd : v (e x - algebraMap k K' d) < 1
  hd : d ^ 15 + 1 ≠ 0
  hy : y ^ 16 + y = e x ^ 16 / (e x ^ 15 + 1)
  hyc : v (y - algebraMap k K' c) < 1
variable {e : K →ₐ[k] K'} {v : Valuation K' ℤᵐ⁰} {A : Subalgebra k K} {t x : K} {y : K'} {c d : k}
theorem StepHyp.hy1 (H : StepHyp e v A t x y c d) : v y ≤ 1 := by
  have : y = (y - algebraMap k K' c) + algebraMap k K' c := by ring
  rw [this]
  exact Valuation.map_add_le v H.hyc.le (FiniteField.valuation_algebraMap_le_one v c)
theorem StepHyp.hE (H : StepHyp e v A t x y c d) : v (e x ^ 15 + 1) = 1 := by
  apply val_one_of_sub_lt v (b := algebraMap k K' (d ^ 15 + 1))
  · have : e x ^ 15 + 1 - algebraMap k K' (d ^ 15 + 1) = e x ^ 15 - (algebraMap k K' d) ^ 15 := by
      rw [map_add, map_pow, map_one]; ring
    rw [this]
    exact pow_sub_lt v (H.hA x H.hxA) (FiniteField.valuation_algebraMap_le_one v d) H.hxd 15
  · exact val_const v _ H.hd
theorem StepHyp.hu (H : StepHyp e v A t x y c d) :
    v (1 + (y - algebraMap k K' c) ^ 15) = 1 := by
  apply val_one_of_sub_lt v (b := 1)
  · rw [add_sub_cancel_left, v.map_pow]
    exact pow_lt_one₀ zero_le H.hyc (by norm_num)
  · exact v.map_one
theorem StepHyp.hzu (H : StepHyp e v A t x y c d) :
    (e x ^ 15 + 1) * ((y - algebraMap k K' c) * (1 + (y - algebraMap k K' c) ^ 15)) =
      e (x ^ 16 - (x ^ 15 + 1) * algebraMap k K (c + c ^ 16)) := by
  have hE0 : e x ^ 15 + 1 ≠ 0 := by
    intro h0; have := H.hE; rw [h0, v.map_zero] at this; exact zero_ne_one this
  have h16 : (y - algebraMap k K' c) ^ 16 = y ^ 16 - (algebraMap k K' c) ^ 16 := by
    have := sub_pow_char_pow (R := K') (p := 2) y (algebraMap k K' c) (n := 4)
    norm_num at this; exact this
  have h1 : (y - algebraMap k K' c) * (1 + (y - algebraMap k K' c) ^ 15) =
      (y ^ 16 + y) - (algebraMap k K' c + (algebraMap k K' c) ^ 16) := by
    have : (y - algebraMap k K' c) * (1 + (y - algebraMap k K' c) ^ 15) =
        (y - algebraMap k K' c) + (y - algebraMap k K' c) ^ 16 := by ring
    rw [this, h16]; ring
  rw [h1, H.hy, map_sub, map_mul, map_pow, map_add, map_pow, map_one, e.commutes, map_add,
    map_pow]
  field_simp
theorem StepHyp.key (H : StepHyp e v A t x y c d) :
    ∀ g ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v g < 1 →
      ∃ b ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v b = 1 ∧
        ∃ a ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), b * g = e t * a := by
  intro g hg hgv
  set S := Algebra.adjoin k (e '' (A : Set K) ∪ {y}) with hSdef
  have hyS : y ∈ S := Algebra.subset_adjoin (Or.inr rfl)
  have heS : ∀ a ∈ A, e a ∈ S := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hzS : y - algebraMap k K' c ∈ S := sub_mem hyS (Subalgebra.algebraMap_mem _ c)
  have hS1 := adjoin_le_one e v A y H.hA H.hy1
  have het0 : v (e t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero_iff e e.toRingHom.injective).mpr H.ht0
  obtain ⟨r, hr, s, hs, hgrs⟩ := dec e A y c g hg
  have hzs : v ((y - algebraMap k K' c) * s) < 1 := by
    rw [v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hS1 s hs)) H.hyc
  have her : v (e r) < 1 := by
    have : e r = g - (y - algebraMap k K' c) * s := by rw [hgrs]; ring
    rw [this]; exact sub_lt_of_lt v hgv hzs
  have hdiv : ∀ q : K, v (e q) < 1 → v (e (q / t)) ≤ 1 := by
    intro q hq
    rw [map_div₀, v.map_div, div_le_one₀ (zero_lt_iff.mpr het0)]
    exact H.hD q hq
  obtain ⟨a1, ha1, b1, hb1, hvb1, hab1⟩ := H.hC (r / t) (hdiv r her)
  set d0 : K := x ^ 16 - (x ^ 15 + 1) * algebraMap k K (c + c ^ 16) with hd0
  have hd0A : d0 ∈ A := sub_mem (pow_mem H.hxA 16)
    (mul_mem (add_mem (pow_mem H.hxA 15) (one_mem _)) (A.algebraMap_mem _))
  have hvd0 : v (e d0) < 1 := by
    rw [← H.hzu, v.map_mul, v.map_mul, H.hE, H.hu, one_mul, mul_one]; exact H.hyc
  obtain ⟨a2, ha2, b2, hb2, hvb2, hab2⟩ := H.hC (d0 / t) (hdiv d0 hvd0)
  have H1 : e b1 * e r = e t * e a1 := by
    rw [← map_mul, ← map_mul, ← hab1]; congr 1; field_simp [H.ht0]
  have H2 : e b2 * e d0 = e t * e a2 := by
    rw [← map_mul, ← map_mul, ← hab2]; congr 1; field_simp [H.ht0]
  have hzu := H.hzu
  rw [← hd0] at hzu
  have hxS : e x ^ 15 + 1 ∈ S := add_mem (pow_mem (heS x H.hxA) 15) (one_mem _)
  have huS : 1 + (y - algebraMap k K' c) ^ 15 ∈ S := add_mem (one_mem _) (pow_mem hzS 15)
  refine ⟨e b1 * e b2 * (e x ^ 15 + 1) * (1 + (y - algebraMap k K' c) ^ 15),
    mul_mem (mul_mem (mul_mem (heS b1 hb1) (heS b2 hb2)) hxS) huS, ?_,
    e b2 * (e x ^ 15 + 1) * (1 + (y - algebraMap k K' c) ^ 15) * e a1 + e b1 * s * e a2, ?_, ?_⟩
  · rw [v.map_mul, v.map_mul, v.map_mul, hvb1, hvb2, H.hE, H.hu]; simp
  · exact add_mem (mul_mem (mul_mem (mul_mem (heS b2 hb2) hxS) huS) (heS a1 ha1))
      (mul_mem (mul_mem (heS b1 hb1) hs) (heS a2 ha2))
  · rw [hgrs]
    linear_combination (e b2 * (e x ^ 15 + 1) * (1 + (y - algebraMap k K' c) ^ 15)) * H1 +
      (e b1 * s * e b2) * hzu + (e b1 * s) * H2
theorem StepHyp.descent (H : StepHyp e v A t x y c d) :
    ∀ n : ℕ, ∀ f : K', v f ≤ 1 → ∀ B ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v B = 1 →
      B * e t ^ n * f ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}) →
      ∃ b ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v b = 1 ∧
        b * f ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}) := by
  intro n
  induction n with
  | zero =>
    intro f _ B hB hvB hmem
    exact ⟨B, hB, hvB, by simpa using hmem⟩
  | succ n ih =>
    intro f hf B hB hvB hmem
    have het0 : e t ≠ 0 := (map_ne_zero_iff e e.toRingHom.injective).mpr H.ht0
    have hv : v (B * e t ^ (n + 1) * f) < 1 := by
      rw [v.map_mul, v.map_mul, hvB, one_mul, v.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hf) (pow_lt_one₀ zero_le H.ht (by omega))
    obtain ⟨b', hb', hvb', a', ha', hba⟩ := H.key _ hmem hv
    have : b' * B * e t ^ n * f = a' := by
      apply mul_left_cancel₀ het0
      rw [← hba]; ring
    exact ih f hf (b' * B) (mul_mem hb' hB) (by rw [v.map_mul, hvb', hvB, one_mul])
      (by rw [this]; exact ha')
theorem StepHyp.cprop (H : StepHyp e v A t x y c d)
    (hgen : ∀ f : K', ∃ q : K[X], f = q.eval₂ (e : K →+* K') y) :
    ∀ f : K', v f ≤ 1 → ∃ a ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}),
      ∃ b ∈ Algebra.adjoin k (e '' (A : Set K) ∪ {y}), v b = 1 ∧ b * f = a := by
  intro f hf
  set S := Algebra.adjoin k (e '' (A : Set K) ∪ {y}) with hSdef
  have hyS : y ∈ S := Algebra.subset_adjoin (Or.inr rfl)
  have heS : ∀ a ∈ A, e a ∈ S := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have het0 : v (e t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero_iff e e.toRingHom.injective).mpr H.ht0
  have hpoly : ∀ q : K[X], ∃ n : ℕ, ∃ B ∈ A, v (e B) = 1 ∧
      e B * e t ^ n * q.eval₂ (e : K →+* K') y ∈ S := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      obtain ⟨n, hn⟩ := arch (v (e t)) (v (e a)) het0 H.ht
      have : v (e (t ^ n * a)) ≤ 1 := by rw [map_mul, v.map_mul, map_pow, v.map_pow]; exact hn
      obtain ⟨a', ha', b', hb', hvb', hab'⟩ := H.hC _ this
      refine ⟨n, b', hb', hvb', ?_⟩
      rw [eval₂_C]
      have : e b' * e t ^ n * (e : K →+* K') a = e a' := by
        rw [← hab']; simp only [AlgHom.coe_toRingHom, map_mul, map_pow]; ring
      rw [this]; exact heS a' ha'
    | add p q hp hq =>
      obtain ⟨n1, B1, hB1, hv1, hm1⟩ := hp
      obtain ⟨n2, B2, hB2, hv2, hm2⟩ := hq
      refine ⟨n1 + n2, B1 * B2, mul_mem hB1 hB2, by rw [map_mul, v.map_mul, hv1, hv2, one_mul], ?_⟩
      have : e (B1 * B2) * e t ^ (n1 + n2) * (p + q).eval₂ (e : K →+* K') y =
          (e B2 * e t ^ n2) * (e B1 * e t ^ n1 * p.eval₂ (e : K →+* K') y) +
          (e B1 * e t ^ n1) * (e B2 * e t ^ n2 * q.eval₂ (e : K →+* K') y) := by
        rw [eval₂_add, map_mul]; ring
      rw [this]
      have htS : e t ∈ S := heS t H.htA
      exact add_mem (mul_mem (mul_mem (heS B2 hB2) (pow_mem htS _)) hm1)
        (mul_mem (mul_mem (heS B1 hB1) (pow_mem htS _)) hm2)
    | monomial m a ih =>
      obtain ⟨n, B, hB, hv, hm⟩ := ih
      refine ⟨n, B, hB, hv, ?_⟩
      have : e B * e t ^ n * (C a * X ^ (m + 1)).eval₂ (e : K →+* K') y =
          (e B * e t ^ n * (C a * X ^ m).eval₂ (e : K →+* K') y) * y := by
        simp only [eval₂_mul, eval₂_C, eval₂_X_pow]; ring
      rw [this]; exact mul_mem hm hyS
  obtain ⟨q, rfl⟩ := hgen f
  obtain ⟨n, B, hB, hvB, hm⟩ := hpoly q
  obtain ⟨b, hb, hvb, hbf⟩ := H.descent n _ hf (e B) (heS B hB) hvB hm
  exact ⟨_, hbf, b, hb, hvb, rfl⟩
theorem StepHyp.dprop (H : StepHyp e v A t x y c d)
    (hgen : ∀ f : K', ∃ q : K[X], f = q.eval₂ (e : K →+* K') y) :
    ∀ r : K', v r < 1 → v r ≤ v (e t) := by
  intro r hr
  obtain ⟨a, ha, b, hb, hvb, hba⟩ := H.cprop hgen r hr.le
  have hva : v a = v r := by rw [← hba, v.map_mul, hvb, one_mul]
  obtain ⟨r0, hr0, s, hs, hars⟩ := dec e A y c a ha
  have hS1 := adjoin_le_one e v A y H.hA H.hy1
  have hzt : v (y - algebraMap k K' c) ≤ v (e t) := by
    have hz : v (y - algebraMap k K' c) = v (e (x ^ 16 - (x ^ 15 + 1) * algebraMap k K (c + c ^ 16))) := by
      rw [← H.hzu, v.map_mul, v.map_mul, H.hE, H.hu, one_mul, mul_one]
    rw [hz]; apply H.hD; rw [← hz]; exact H.hyc
  have hzs : v ((y - algebraMap k K' c) * s) ≤ v (e t) := by
    rw [v.map_mul]; exact le_trans (mul_le_of_le_one_right' (hS1 s hs)) hzt
  have hzs1 : v ((y - algebraMap k K' c) * s) < 1 := lt_of_le_of_lt hzs H.ht
  have her : v (e r0) < 1 := by
    have : e r0 = a - (y - algebraMap k K' c) * s := by rw [hars]; ring
    rw [this]; exact sub_lt_of_lt v (by rw [hva]; exact hr) hzs1
  rw [← hva, hars]
  exact Valuation.map_add_le v (H.hD r0 her) hzs
end Key
section Base
variable {k : Type*} [Field k] [Finite k]
theorem algebraMap_poly_mem (q : k[X]) :
    algebraMap k[X] (RatFunc k) q ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)} := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih =>
    rw [show (C a * X ^ (n + 1) : k[X]) = (C a * X ^ n) * X by ring, map_mul, RatFunc.algebraMap_X]
    exact mul_mem ih (Algebra.subset_adjoin rfl)
theorem base_props (v : Valuation (RatFunc k) ℤᵐ⁰) (p0 : k)
    (hv : v (RatFunc.X - algebraMap k (RatFunc k) p0) < 1) :
    (∀ a ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)}, v a ≤ 1) ∧
    (∀ f, v f ≤ 1 → ∃ a ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)},
      ∃ b ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)}, v b = 1 ∧ b * f = a) ∧
    (∀ r, v r < 1 → v r ≤ v (RatFunc.X - algebraMap k (RatFunc k) p0)) := by
  set T := RatFunc.X - algebraMap k (RatFunc k) p0 with hTdef
  set A := Algebra.adjoin k {(RatFunc.X : RatFunc k)} with hAdef
  have hT : T = algebraMap k[X] (RatFunc k) (X - C p0) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; rfl
  have hX1 : v RatFunc.X ≤ 1 := by
    have : (RatFunc.X : RatFunc k) = T + algebraMap k (RatFunc k) p0 := by rw [hTdef]; ring
    rw [this]; exact Valuation.map_add_le v hv.le (FiniteField.valuation_algebraMap_le_one v p0)
  have hA : ∀ a ∈ A, v a ≤ 1 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem g hg => rw [Set.mem_singleton_iff] at hg; subst hg; exact hX1
    | algebraMap r => exact FiniteField.valuation_algebraMap_le_one v r
    | add g1 g2 _ _ ih1 ih2 => exact Valuation.map_add_le v ih1 ih2
    | mul g1 g2 _ _ ih1 ih2 => rw [v.map_mul]; exact mul_le_one' ih1 ih2
  have hTA : T ∈ A := by rw [hT]; exact algebraMap_poly_mem _
  have hval1 : ∀ q : k[X], q.eval p0 ≠ 0 → v (algebraMap k[X] (RatFunc k) q) = 1 := by
    intro q hq
    obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (a := p0) (p := q)
    apply val_one_of_sub_lt v (b := algebraMap k (RatFunc k) (q.eval p0))
    · have : algebraMap k[X] (RatFunc k) q - algebraMap k (RatFunc k) (q.eval p0) =
          T * algebraMap k[X] (RatFunc k) w := by
        rw [hT, ← map_mul, ← hw, map_sub, RatFunc.algebraMap_C]; rfl
      rw [this, v.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hA _ (algebraMap_poly_mem w))) hv
    · exact val_const v _ hq
  have hdecomp : ∀ q : k[X], q ≠ 0 → ∃ n : ℕ, ∃ q' : k[X], q'.eval p0 ≠ 0 ∧
      algebraMap k[X] (RatFunc k) q = T ^ n * algebraMap k[X] (RatFunc k) q' := by
    intro q hq
    obtain ⟨q', hq', hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq p0
    refine ⟨q.rootMultiplicity p0, q', ?_, ?_⟩
    · intro h0; exact hndvd (dvd_iff_isRoot.mpr h0)
    · conv_lhs => rw [hq']
      rw [map_mul, map_pow, ← hT]
  have hT0 : T ≠ 0 := by
    rw [hT]; intro h0
    exact X_sub_C_ne_zero p0 ((map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mp h0)
  have hvT0 : v T ≠ 0 := (Valuation.ne_zero_iff v).mpr hT0
  have hpos : ∀ n : ℕ, 0 < v T ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n hvT0)
  have hstrict : ∀ n : ℕ, v T ^ (n + 1) < v T ^ n := by
    intro n; rw [pow_succ]; exact mul_lt_of_lt_one_right (hpos n) hv
  have hkey : ∀ f : RatFunc k, f ≠ 0 → ∃ α β : ℕ, ∃ n' d' : k[X], n'.eval p0 ≠ 0 ∧ d'.eval p0 ≠ 0 ∧
      f * (T ^ β * algebraMap k[X] (RatFunc k) d') = T ^ α * algebraMap k[X] (RatFunc k) n' := by
    intro f hf
    obtain ⟨α, n', hn', hnum⟩ := hdecomp _ (RatFunc.num_ne_zero hf)
    obtain ⟨β, d', hd', hden⟩ := hdecomp _ (RatFunc.denom_ne_zero f)
    refine ⟨α, β, n', d', hn', hd', ?_⟩
    have hden0 : algebraMap k[X] (RatFunc k) (RatFunc.denom f) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr (RatFunc.denom_ne_zero f)
    have hfd := RatFunc.num_div_denom f
    set N := algebraMap k[X] (RatFunc k) (RatFunc.num f)
    set D := algebraMap k[X] (RatFunc k) (RatFunc.denom f)
    rw [← hden, ← hnum, ← hfd]
    field_simp
  have hvals : ∀ f : RatFunc k, ∀ α β : ℕ, ∀ n' d' : k[X], n'.eval p0 ≠ 0 → d'.eval p0 ≠ 0 →
      f * (T ^ β * algebraMap k[X] (RatFunc k) d') = T ^ α * algebraMap k[X] (RatFunc k) n' →
      v f * v T ^ β = v T ^ α := by
    intro f α β n' d' hn' hd' heq
    have := congrArg v heq
    rw [v.map_mul, v.map_mul, v.map_mul, hval1 _ hd', hval1 _ hn', v.map_pow, v.map_pow] at this
    simpa using this
  refine ⟨hA, ?_, ?_⟩
  · intro f hf
    by_cases hf0 : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, v.map_one, by rw [hf0, mul_zero]⟩
    obtain ⟨α, β, n', d', hn', hd', heq⟩ := hkey f hf0
    have hv' := hvals f α β n' d' hn' hd' heq
    have hβα : β ≤ α := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : v T ^ α ≤ v T ^ β := by rw [← hv']; exact mul_le_of_le_one_left' hf
      have h2 : v T ^ β ≤ v T ^ (α + 1) := pow_le_pow_right_of_le_one' hv.le hlt
      exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) (hstrict α))
    refine ⟨T ^ (α - β) * algebraMap k[X] (RatFunc k) n', mul_mem (pow_mem hTA _) (algebraMap_poly_mem _),
      algebraMap k[X] (RatFunc k) d', algebraMap_poly_mem _, hval1 _ hd', ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero β hT0)
    calc T ^ β * (algebraMap k[X] (RatFunc k) d' * f) = f * (T ^ β * algebraMap k[X] (RatFunc k) d') := by ring
      _ = T ^ α * algebraMap k[X] (RatFunc k) n' := heq
      _ = T ^ β * (T ^ (α - β) * algebraMap k[X] (RatFunc k) n') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hβα]
  · intro r hr
    by_cases hr0 : r = 0
    · rw [hr0, v.map_zero]; exact zero_le
    obtain ⟨α, β, n', d', hn', hd', heq⟩ := hkey r hr0
    have hv' := hvals r α β n' d' hn' hd' heq
    have hβα : β < α := by
      by_contra hle
      rw [not_lt] at hle
      have h1 : v T ^ β ≤ v T ^ α := pow_le_pow_right_of_le_one' hv.le hle
      have h2 : v T ^ α < v T ^ β := by rw [← hv']; exact mul_lt_of_lt_one_left (hpos β) hr
      exact lt_irrefl _ (lt_of_lt_of_le h2 h1)
    have : v r = v T ^ (α - β) := by
      apply mul_right_cancel₀ (pow_ne_zero β hvT0)
      rw [hv', ← pow_add, Nat.sub_add_cancel hβα.le]
    rw [this]
    calc v T ^ (α - β) ≤ v T ^ 1 := pow_le_pow_right_of_le_one' hv.le (by omega)
      _ = v T := pow_one _
end Base
section Resid
variable {k : Type*} [Field k] [Finite k]
theorem c0mul (a b : PowerSeries k) :
    PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
theorem resid_adjoin {K : Type*} [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (ι : K →ₐ[k] LaurentSeries k) (S : Set K)
    (hS : ∀ s ∈ S, v s ≤ 1 ∧ ∃ g : PowerSeries k, ι s = (g : LaurentSeries k) ∧
      v (s - algebraMap k K (PowerSeries.coeff 0 g)) < 1) :
    ∀ a ∈ Algebra.adjoin k S, v a ≤ 1 ∧ ∃ g : PowerSeries k, ι a = (g : LaurentSeries k) ∧
      v (a - algebraMap k K (PowerSeries.coeff 0 g)) < 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem g hg => exact hS g hg
  | algebraMap r =>
    refine ⟨FiniteField.valuation_algebraMap_le_one v r, PowerSeries.C r, ?_, ?_⟩
    · rw [ι.commutes, LaurentSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    · rw [PowerSeries.coeff_zero_C, sub_self, v.map_zero]; exact zero_lt_one
  | add g1 g2 _ _ ih1 ih2 =>
    obtain ⟨hv1, q1, hq1, hr1⟩ := ih1
    obtain ⟨hv2, q2, hq2, hr2⟩ := ih2
    refine ⟨Valuation.map_add_le v hv1 hv2, q1 + q2, by rw [map_add, hq1, hq2, map_add], ?_⟩
    have : g1 + g2 - algebraMap k K (PowerSeries.coeff 0 (q1 + q2)) =
        (g1 - algebraMap k K (PowerSeries.coeff 0 q1)) + (g2 - algebraMap k K (PowerSeries.coeff 0 q2)) := by
      rw [map_add, map_add]; ring
    rw [this]; exact Valuation.map_add_lt v hr1 hr2
  | mul g1 g2 _ _ ih1 ih2 =>
    obtain ⟨hv1, q1, hq1, hr1⟩ := ih1
    obtain ⟨hv2, q2, hq2, hr2⟩ := ih2
    refine ⟨by rw [v.map_mul]; exact mul_le_one' hv1 hv2, q1 * q2,
      by rw [map_mul, hq1, hq2, map_mul], ?_⟩
    rw [c0mul, map_mul]
    exact mul_sub_lt v hr1 hr2 (FiniteField.valuation_algebraMap_le_one v _) hv2
theorem assemble {K : Type*} [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (ι : K →ₐ[k] LaurentSeries k) (A : Subalgebra k K)
    (hC : ∀ f, v f ≤ 1 → ∃ a ∈ A, ∃ b ∈ A, v b = 1 ∧ b * f = a)
    (hR : ∀ a ∈ A, v a ≤ 1 ∧ ∃ g : PowerSeries k, ι a = (g : LaurentSeries k) ∧
      v (a - algebraMap k K (PowerSeries.coeff 0 g)) < 1) :
    ∀ f, v f ≤ 1 → ∃ g : PowerSeries k, ι f = (g : LaurentSeries k) ∧
      v (f - algebraMap k K (PowerSeries.coeff 0 g)) < 1 := by
  intro f hf
  obtain ⟨a, ha, b, hb, hvb, hba⟩ := hC f hf
  obtain ⟨_, ga, hga, hra⟩ := hR a ha
  obtain ⟨_, gb, hgb, hrb⟩ := hR b hb
  have hβ : PowerSeries.coeff 0 gb ≠ 0 := by
    intro h0
    rw [h0, map_zero, sub_zero, hvb] at hrb
    exact lt_irrefl _ hrb
  have hb0 : b ≠ 0 := by intro h0; rw [h0, v.map_zero] at hvb; exact zero_ne_one hvb
  have hcc : PowerSeries.constantCoeff gb ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hinv : ((gb⁻¹ : PowerSeries k) : LaurentSeries k) = ((gb : PowerSeries k) : LaurentSeries k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel gb hcc, map_one]
  refine ⟨ga * gb⁻¹, ?_, ?_⟩
  · have hιb : ι b ≠ 0 := (map_ne_zero_iff ι ι.toRingHom.injective).mpr hb0
    rw [map_mul, hinv, ← hga, ← hgb, ← hba, map_mul]
    field_simp
  · set γ := PowerSeries.coeff 0 (ga * gb⁻¹) with hγ
    have hγβ : γ * PowerSeries.coeff 0 gb = PowerSeries.coeff 0 ga := by
      rw [hγ, c0mul, PowerSeries.coeff_zero_eq_constantCoeff_apply gb⁻¹,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        mul_assoc, inv_mul_cancel₀ hβ, mul_one]
    have hf' : f = a / b := by rw [← hba]; field_simp
    have : f - algebraMap k K γ = ((a - algebraMap k K (PowerSeries.coeff 0 ga)) -
        algebraMap k K γ * (b - algebraMap k K (PowerSeries.coeff 0 gb))) / b := by
      rw [hf', ← hγβ, map_mul]; field_simp; ring
    rw [this, v.map_div, hvb, div_one]
    apply sub_lt_of_lt v hra
    rw [v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (FiniteField.valuation_algebraMap_le_one v γ)) hrb
end Resid
end TaylorGen
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG Polynomial
open scoped WithZero
namespace TaylorPt
theorem card_F256 : Fintype.card F256 = 256 := by
  have hf : QEC.Coding.f256Modulus ≠ 0 := QEC.Coding.f256Modulus_monic.ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F256)
  have h2 : Module.finrank (ZMod 2) F256 = 8 := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, QEC.Coding.f256Modulus_natDegree]
  rw [h1, h2, ZMod.card]; norm_num
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
theorem pow256 (x : F256) : x ^ 256 = x := by
  have := FiniteField.pow_card x; rwa [card_F256] at this
theorem frob16_add (a b : F256) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
  have := add_pow_char_pow (R := F256) (p := 2) a b (n := 4); norm_num at this; exact this
theorem neg_eq (a : F256) : -a = a := CharTwo.neg_eq a
theorem phi_good (p : F256) (hp : p ^ 16 + p ≠ 0) :
    (p ^ 16 / (p ^ 15 + 1)) ^ 16 = p ^ 16 / (p ^ 15 + 1) ∧ p ^ 16 / (p ^ 15 + 1) ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hd : p ^ 15 + 1 ≠ 0 := by
    intro h0
    apply hp
    have h1 : p ^ 15 = 1 := by
      have := eq_neg_of_add_eq_zero_left h0; rw [neg_eq] at this; exact this
    have : p ^ 16 = p := by rw [pow_succ, h1, one_mul]
    rw [this, CharTwo.add_self_eq_zero]
  constructor
  · rw [div_pow, ← pow_mul, frob16_add, ← pow_mul, one_pow]
    have h256 : p ^ (16 * 16) = p := pow256 p
    have hd2 : p ^ (15 * 16) + 1 ≠ 0 := by
      have : p ^ (15 * 16) + 1 = (p ^ 15 + 1) ^ 16 := by rw [frob16_add, ← pow_mul, one_pow]
      rw [this]; exact pow_ne_zero _ hd
    rw [h256, div_eq_div_iff hd2 hd]
    have e1 : p * (p ^ 15 + 1) = p ^ 16 + p := by ring
    have e2 : p ^ 16 * (p ^ (15 * 16) + 1) = p ^ (16 * 16) + p ^ 16 := by ring
    rw [e1, e2, h256]; ring
  · exact div_ne_zero (pow_ne_zero _ hp0) hd
theorem good_coord (h : ℕ) (p : Fin (h + 1) → F256) (hp : IsGoodPt h p) :
    ∀ i : Fin (h + 1), p i ^ 16 + p i ≠ 0 := by
  intro i
  induction i using Fin.induction with
  | zero => exact hp.1
  | succ i ih =>
    rw [hp.2 i]; exact (phi_good _ ih).2
end TaylorPt
namespace TaylorMain
noncomputable section
open TaylorPt TaylorGen
abbrev Lser := LaurentSeries F256
instance charPL : CharP Lser 2 :=
  charP_of_injective_algebraMap (algebraMap F256 Lser).injective 2
theorem coe_inv (q : PowerSeries F256) (hq : PowerSeries.constantCoeff q ≠ 0) :
    ((q⁻¹ : PowerSeries F256) : Lser) = ((q : PowerSeries F256) : Lser)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, PowerSeries.mul_inv_cancel q hq, map_one]
theorem coe_ne_zero (q : PowerSeries F256) (hq : PowerSeries.constantCoeff q ≠ 0) :
    ((q : PowerSeries F256) : Lser) ≠ 0 := by
  intro h0
  apply hq
  have : q = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  rw [this, map_zero]
def phi0 (a : F256) : F256[X] →ₐ[F256] Lser :=
  Polynomial.aeval ((PowerSeries.C a + PowerSeries.X : PowerSeries F256) : Lser)
theorem phi0_ne (a : F256) (q : F256[X]) (hq : q ≠ 0) : phi0 a q ≠ 0 := by
  have h1 : phi0 a q = HahnSeries.ofPowerSeries ℤ F256
      (Polynomial.aeval (PowerSeries.C a + PowerSeries.X : PowerSeries F256) q) := by
    rw [phi0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
  have h2 : Polynomial.aeval (PowerSeries.C a + PowerSeries.X : PowerSeries F256) q =
      ((q.comp (X + C a) : F256[X]) : PowerSeries F256) := by
    rw [Polynomial.comp_eq_aeval]
    have : (PowerSeries.C a + PowerSeries.X : PowerSeries F256) =
        Polynomial.coeToPowerSeries.algHom F256 (X + C a : F256[X]) := by
      rw [Polynomial.coeToPowerSeries.algHom_apply]; simp; ring
    rw [this, Polynomial.aeval_algHom_apply, Polynomial.coeToPowerSeries.algHom_apply]
    simp
  have hcomp : q.comp (X + C a) ≠ 0 := by
    intro h0
    apply hq
    have : (q.comp (X + C a)).comp (X - C a) = q := by
      rw [Polynomial.comp_assoc]; simp
    rw [← this, h0, Polynomial.zero_comp]
  rw [h1, h2]
  intro h0
  apply hcomp
  apply Polynomial.coe_injective
  rw [Polynomial.coe_zero]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero]
  exact h0
def iota0 (a : F256) : RatFunc F256 →ₐ[F256] Lser :=
  RatFunc.liftAlgHom (phi0 a) (by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact phi0_ne a q (nonZeroDivisors.ne_zero hq))
theorem iota0_X (a : F256) :
    iota0 a RatFunc.X = ((PowerSeries.C a + PowerSeries.X : PowerSeries F256) : Lser) := by
  have : (RatFunc.X : RatFunc F256) = algebraMap F256[X] (RatFunc F256) X /
      algebraMap F256[X] (RatFunc F256) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [this, iota0, RatFunc.liftAlgHom_apply_div, map_one, div_one, phi0, Polynomial.aeval_X]
def stepPoly (m : ℕ) : Polynomial (SourceField m) :=
  sourceStepPolynomial (sourceDistinguishedPlace m) (sourceDistinguishedCoordinate m)
    (sourceDistinguishedCoordinate_order m)
def iotaStep (m : ℕ) (ι : SourceField m →ₐ[F256] Lser) (w : Lser)
    (hw : (stepPoly m).eval₂ (ι : SourceField m →+* Lser) w = 0) :
    SourceField (m + 1) →ₐ[F256] Lser :=
  { (AdjoinRoot.lift (ι : SourceField m →+* Lser) w hw : AdjoinRoot (stepPoly m) →+* Lser) with
    commutes' := fun c => by
      change AdjoinRoot.lift (ι : SourceField m →+* Lser) w hw
        (AdjoinRoot.of (stepPoly m) (algebraMap F256 (SourceField m) c)) = _
      rw [AdjoinRoot.lift_of]
      exact ι.commutes c }
theorem iotaStep_emb (m : ℕ) (ι : SourceField m →ₐ[F256] Lser) (w : Lser)
    (hw : (stepPoly m).eval₂ (ι : SourceField m →+* Lser) w = 0) (z : SourceField m) :
    iotaStep m ι w hw (sourceRecursionEmbedding m z) = ι z := by
  change AdjoinRoot.lift (ι : SourceField m →+* Lser) w hw (AdjoinRoot.of (stepPoly m) z) = _
  rw [AdjoinRoot.lift_of]; rfl
theorem coord_root (m : ℕ) : sourceCoordinates (m + 1) (m + 1) =
    (show SourceField (m + 1) from AdjoinRoot.root (stepPoly m))⁻¹ := by
  rw [sourceCoordinates_last]; rfl
theorem iotaStep_coord (m : ℕ) (ι : SourceField m →ₐ[F256] Lser) (w : Lser)
    (hw : (stepPoly m).eval₂ (ι : SourceField m →+* Lser) w = 0) :
    iotaStep m ι w hw (sourceCoordinates (m + 1) (m + 1)) = w⁻¹ := by
  rw [coord_root, map_inv₀]
  congr 1
  change AdjoinRoot.lift (ι : SourceField m →+* Lser) w hw (AdjoinRoot.root (stepPoly m)) = _
  rw [AdjoinRoot.lift_root]
theorem stepPoly_explicit (m : ℕ) : stepPoly m =
    X ^ 16 + C (sourceStepRhs (sourceDistinguishedCoordinate m))⁻¹ * X ^ 15 +
      C (sourceStepRhs (sourceDistinguishedCoordinate m))⁻¹ :=
  sourceStepPolynomial_eq_explicit _ _ _
theorem root_eq (m : ℕ) (ι : SourceField m →ₐ[F256] Lser) (S Y : PowerSeries F256)
    (hιx : ι (sourceDistinguishedCoordinate m) = (S : Lser))
    (hS : PowerSeries.constantCoeff (S ^ 15 + 1) ≠ 0)
    (hY0 : PowerSeries.constantCoeff Y ≠ 0)
    (hY1 : PowerSeries.constantCoeff (Y ^ 15 + 1) ≠ 0)
    (hYS : Y ^ 16 + Y = phiS S) :
    (stepPoly m).eval₂ (ι : SourceField m →+* Lser) ((Y : Lser))⁻¹ = 0 := by
  have hR : ι (sourceStepRhs (sourceDistinguishedCoordinate m)) = (Y : Lser) ^ 16 + (Y : Lser) := by
    have hc : ((Y ^ 16 + Y : PowerSeries F256) : Lser) = ((phiS S : PowerSeries F256) : Lser) := by
      rw [hYS]
    rw [map_add, map_pow] at hc
    rw [hc, phiS, map_mul, coe_inv _ hS, map_pow, map_add, map_pow, map_one, sourceStepRhs,
      map_div₀, map_pow, map_add, map_pow, map_one, hιx, div_eq_mul_inv]
  have hY : (Y : Lser) ≠ 0 := coe_ne_zero Y hY0
  have hY15 : (Y : Lser) ^ 15 + 1 ≠ 0 := by
    have := coe_ne_zero _ hY1
    rwa [map_add, map_pow, map_one] at this
  have hRne : (Y : Lser) ^ 16 + (Y : Lser) ≠ 0 := by
    have : (Y : Lser) ^ 16 + (Y : Lser) = (Y : Lser) * ((Y : Lser) ^ 15 + 1) := by ring
    rw [this]; exact mul_ne_zero hY hY15
  rw [stepPoly_explicit]
  simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C]
  rw [AlgHom.coe_toRingHom, map_inv₀, hR]
  have h2 : (2 : Lser) = 0 := CharTwo.two_eq_zero
  field_simp
  linear_combination (1 + (Y : Lser) ^ 15) * h2
theorem T_ne_facts (p : F256) (hp : p ^ 16 + p ≠ 0) : p ≠ 0 ∧ p ^ 15 + 1 ≠ 0 := by
  refine ⟨by rintro rfl; simp at hp, ?_⟩
  intro h0
  apply hp
  have h1 : p ^ 15 = 1 := by
    have := eq_neg_of_add_eq_zero_left h0; rw [neg_eq] at this; exact this
  have : p ^ 16 = p := by rw [pow_succ, h1, one_mul]
  rw [this, CharTwo.add_self_eq_zero]
theorem ptc_eq {h : ℕ} (p : Fin (h + 1) → F256) (i : ℕ) (hi : i ≤ h) :
    ptc p i = p ⟨i, by omega⟩ := by
  unfold ptc; rw [dif_pos (by omega)]
theorem good_facts {h : ℕ} (P : Pt h) (i : ℕ) (hi : i ≤ h) :
    ptc P.1 i ≠ 0 ∧ ptc P.1 i ^ 15 + 1 ≠ 0 := by
  rw [ptc_eq P.1 i hi]
  exact T_ne_facts _ (good_coord h P.1 P.2 ⟨i, by omega⟩)
theorem cc_ser {h : ℕ} (P : Pt h) (i : ℕ) (hi : i ≤ h) :
    PowerSeries.constantCoeff (ser P.1 i) = ptc P.1 i := by
  rw [ptc_eq P.1 i hi]
  exact (ser_spec h P).1 ⟨i, by omega⟩
theorem ser_rel {h : ℕ} (P : Pt h) (m : ℕ) (hm : m + 1 ≤ h) :
    ser P.1 (m + 1) ^ 16 + ser P.1 (m + 1) = phiS (ser P.1 m) :=
  (ser_spec h P).2 ⟨m, by omega⟩
theorem root_hyps {h : ℕ} (P : Pt h) (m : ℕ) (hm : m + 1 ≤ h) :
    PowerSeries.constantCoeff (ser P.1 m ^ 15 + 1) ≠ 0 ∧
    PowerSeries.constantCoeff (ser P.1 (m + 1)) ≠ 0 ∧
    PowerSeries.constantCoeff (ser P.1 (m + 1) ^ 15 + 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_pow, map_one, cc_ser P m (by omega)]; exact (good_facts P m (by omega)).2
  · rw [cc_ser P (m + 1) hm]; exact (good_facts P (m + 1) hm).1
  · rw [map_add, map_pow, map_one, cc_ser P (m + 1) hm]; exact (good_facts P (m + 1) hm).2
def iotaRec {h : ℕ} (P : Pt h) : (m : ℕ) → m ≤ h →
    {ι : SourceField m →ₐ[F256] Lser //
      ι (sourceCoordinates m m) = ((ser P.1 m : PowerSeries F256) : Lser)}
  | 0, _ => ⟨iota0 (ptc P.1 0), by
      show iota0 (ptc P.1 0) RatFunc.X = _
      rw [iota0_X]; rfl⟩
  | m + 1, hm =>
    ⟨iotaStep m (iotaRec P m (by omega)).1 ((ser P.1 (m + 1) : PowerSeries F256) : Lser)⁻¹
      (root_eq m (iotaRec P m (by omega)).1 (ser P.1 m) (ser P.1 (m + 1))
        (by rw [← sourceCoordinates_last]; exact (iotaRec P m (by omega)).2)
        (root_hyps P m hm).1 (root_hyps P m hm).2.1 (root_hyps P m hm).2.2 (ser_rel P m hm)),
      by rw [iotaStep_coord, inv_inv]⟩
theorem iotaRec_emb {h : ℕ} (P : Pt h) (m : ℕ) (hm : m + 1 ≤ h) (z : SourceField m) :
    (iotaRec P (m + 1) hm).1 (sourceRecursionEmbedding m z) = (iotaRec P m (by omega)).1 z :=
  iotaStep_emb _ _ _ _ z
theorem iotaRec_coord {h : ℕ} (P : Pt h) : ∀ (m : ℕ) (hm : m ≤ h) (i : ℕ), i ≤ m →
    (iotaRec P m hm).1 (sourceCoordinates m i) = ((ser P.1 i : PowerSeries F256) : Lser) := by
  intro m
  induction m with
  | zero =>
    intro hm i hi
    have : i = 0 := by omega
    subst this
    exact (iotaRec P 0 hm).2
  | succ m ih =>
    intro hm i hi
    by_cases him : i ≤ m
    · rw [sourceCoordinates_succ_of_le m i him, iotaRec_emb P m hm]
      exact ih (by omega) i him
    · have : i = m + 1 := by omega
      subst this
      exact (iotaRec P (m + 1) hm).2
def Alev : (m : ℕ) → Subalgebra F256 (SourceField m)
  | 0 => Algebra.adjoin F256 {(RatFunc.X : RatFunc F256)}
  | m + 1 => Algebra.adjoin F256 ((sourceRecursionEmbedding m) '' (Alev m : Set (SourceField m)) ∪
      {sourceCoordinates (m + 1) (m + 1)})
theorem coords_mem : ∀ (m i : ℕ), i ≤ m → sourceCoordinates m i ∈ Alev m := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    exact Algebra.subset_adjoin rfl
  | succ m ih =>
    intro i hi
    by_cases him : i ≤ m
    · rw [sourceCoordinates_succ_of_le m i him]
      exact Algebra.subset_adjoin (Or.inl ⟨_, ih i him, rfl⟩)
    · have : i = m + 1 := by omega
      subst this
      exact Algebra.subset_adjoin (Or.inr rfl)
instance charPS (m : ℕ) : CharP (SourceField m) 2 :=
  charP_of_injective_algebraMap (algebraMap F256 (SourceField m)).injective 2
instance charPS1 (m : ℕ) : CharP (SourceField (m + 1)) 2 := charPS (m + 1)
theorem hgen (m : ℕ) (f : SourceField (m + 1)) : ∃ q : Polynomial (SourceField m),
    f = q.eval₂ (sourceRecursionEmbedding m : SourceField m →+* SourceField (m + 1))
      (sourceCoordinates (m + 1) (m + 1)) := by
  set e : SourceField m →+* SourceField (m + 1) := (sourceRecursionEmbedding m : SourceField m →+* SourceField (m + 1)) with he
  set r : SourceField (m + 1) := AdjoinRoot.root (stepPoly m) with hr
  set c : SourceField m := (sourceStepRhs (sourceDistinguishedCoordinate m))⁻¹ with hc
  have hy : sourceCoordinates (m + 1) (m + 1) = r⁻¹ := coord_root m
  have hy0 : sourceCoordinates (m + 1) (m + 1) ≠ 0 := fun h0 =>
    sourceCoordinates_transcendental (m + 1) (m + 1) (h0 ▸ isAlgebraic_zero)
  have hr0 : r ≠ 0 := by
    intro h0; apply hy0; rw [hy, h0, inv_zero]
  have heq : r ^ 16 + e c * r ^ 15 + e c = 0 := by
    have hh : (stepPoly m).eval₂ e r = 0 := AdjoinRoot.eval₂_root (stepPoly m)
    rw [stepPoly_explicit] at hh
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C] at hh
    exact hh
  have h2 : (2 : SourceField (m + 1)) = 0 := CharTwo.two_eq_zero
  have key : r = (C c * (1 + X ^ 15)).eval₂ e (sourceCoordinates (m + 1) (m + 1)) := by
    simp only [eval₂_mul, eval₂_C, eval₂_add, eval₂_one, eval₂_X_pow]
    rw [hy, inv_pow]
    field_simp
    linear_combination heq - (e c * r ^ 15 + e c) * h2
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (show AdjoinRoot (stepPoly m) from f)
  refine ⟨p.comp (C c * (1 + X ^ 15)), ?_⟩
  rw [Polynomial.eval₂_comp, ← key]
  change f = p.eval₂ (AdjoinRoot.of (stepPoly m)) (AdjoinRoot.root (stepPoly m))
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq] at hp
  exact hp.symm
theorem eval_iff {F' : Type*} [Field F'] [Algebra F256 F'] (Q : RationalPlace F256 F') (f : F')
    (hf : GlobalPlace.RegularAt Q.place f) (α : F256) :
    Q.evaluateRegular f hf = α ↔ Q.place.valuation (f - algebraMap F256 F' α) < 1 := by
  unfold RationalPlace.evaluateRegular RationalPlace.evaluate
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_eq, Q.constantsEquiv_apply]
  unfold GlobalPlace.constantsToResidue
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, GlobalPlace.residue,
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl
theorem level {h : ℕ} (P : Pt h) : ∀ (m : ℕ) (hm : m ≤ h) (v : Valuation (SourceField m) ℤᵐ⁰),
    (∀ i ≤ m, v (sourceCoordinates m i - algebraMap F256 (SourceField m) (ptc P.1 i)) < 1) →
    (∀ f, v f ≤ 1 → ∃ a ∈ Alev m, ∃ b ∈ Alev m, v b = 1 ∧ b * f = a) ∧
    (∀ r, v r < 1 →
      v r ≤ v (sourceCoordinates m 0 - algebraMap F256 (SourceField m) (ptc P.1 0))) ∧
    (∀ a ∈ Alev m, v a ≤ 1 ∧ ∃ g : PowerSeries F256, (iotaRec P m hm).1 a = (g : Lser) ∧
      v (a - algebraMap F256 (SourceField m) (PowerSeries.coeff 0 g)) < 1) := by
  intro m
  induction m with
  | zero =>
    intro hm v hv
    have hv0 : v (RatFunc.X - algebraMap F256 (RatFunc F256) (ptc P.1 0)) < 1 := hv 0 le_rfl
    obtain ⟨hA, hC, hD⟩ := base_props (k := F256) v (ptc P.1 0) hv0
    refine ⟨hC, hD, ?_⟩
    apply resid_adjoin v (iotaRec P 0 hm).1
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨hA _ (Algebra.subset_adjoin rfl), ser P.1 0, (iotaRec P 0 hm).2, ?_⟩
    have : PowerSeries.coeff 0 (ser P.1 0) = ptc P.1 0 := by
      show PowerSeries.coeff 0 (PowerSeries.C (ptc P.1 0) + PowerSeries.X) = _
      simp
    rw [this]; exact hv0
  | succ m ih =>
    intro hm v hv
    set e := sourceRecursionEmbedding m with he
    set v0 := v.comap (e : SourceField m →+* SourceField (m + 1)) with hv0def
    have hv0 : ∀ i ≤ m, v0 (sourceCoordinates m i - algebraMap F256 (SourceField m) (ptc P.1 i)) < 1 := by
      intro i hi
      rw [hv0def, Valuation.comap_apply, map_sub]
      change v (e (sourceCoordinates m i) - e (algebraMap F256 (SourceField m) (ptc P.1 i))) < 1
      rw [e.commutes, he, ← sourceCoordinates_succ_of_le m i hi]
      exact hv i (by omega)
    obtain ⟨hC0, hD0, hR0⟩ := ih (by omega) v0 hv0
    set t := sourceCoordinates m 0 - algebraMap F256 (SourceField m) (ptc P.1 0) with htdef
    have het : e t = sourceCoordinates (m + 1) 0 - algebraMap F256 (SourceField (m + 1)) (ptc P.1 0) := by
      rw [htdef, map_sub, e.commutes, he, ← sourceCoordinates_succ_of_le m 0 (by omega)]
    have hex : e (sourceCoordinates m m) = sourceCoordinates (m + 1) m := by
      rw [he, ← sourceCoordinates_succ_of_le m m le_rfl]
    have H : StepHyp e v (Alev m) t (sourceCoordinates m m) (sourceCoordinates (m + 1) (m + 1))
        (ptc P.1 (m + 1)) (ptc P.1 m) := by
      refine
        { hA := fun a ha => (hR0 a ha).1
          hC := fun f hf => hC0 f hf
          hD := fun r hr => hD0 r hr
          htA := sub_mem (coords_mem m 0 (by omega)) (Subalgebra.algebraMap_mem _ _)
          ht := by rw [het]; exact hv 0 (by omega)
          ht0 := ?_
          hxA := coords_mem m m le_rfl
          hxd := by rw [hex]; exact hv m (by omega)
          hd := (good_facts P m (by omega)).2
          hy := ?_
          hyc := hv (m + 1) le_rfl }
      · rw [htdef, sub_ne_zero]
        intro h0
        exact sourceCoordinates_transcendental m 0 (h0 ▸ isAlgebraic_algebraMap _)
      · rw [hex, sourceCoordinates_recursion (m + 1) m (by omega)]
        rfl
    have hg := hgen m
    refine ⟨H.cprop hg, ?_, ?_⟩
    · intro r hr; rw [← het]; exact H.dprop hg r hr
    · apply resid_adjoin v (iotaRec P (m + 1) hm).1
      intro s hs
      rcases hs with ⟨a, ha, rfl⟩ | hs
      · obtain ⟨hva, g, hga, hra⟩ := hR0 a ha
        refine ⟨hva, g, ?_, ?_⟩
        · rw [iotaRec_emb P m hm]; exact hga
        · have : e a - algebraMap F256 (SourceField (m + 1)) (PowerSeries.coeff 0 g) =
              e (a - algebraMap F256 (SourceField m) (PowerSeries.coeff 0 g)) := by
            rw [map_sub, e.commutes]
          rw [this]; exact hra
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        refine ⟨H.hy1, ser P.1 (m + 1), iotaRec_coord P (m + 1) hm (m + 1) le_rfl, ?_⟩
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_ser P (m + 1) hm]
        exact hv (m + 1) le_rfl
end
end TaylorMain
open TaylorMain TaylorGen in
theorem solution (h : ℕ) (P : Pt h) (Q : RationalPlace F256 (SourceField h))
    (hQ : IsAgPlace h P Q) :
    ∃ ι : SourceField h →ₐ[F256] LaurentSeries F256,
      (∀ i : Fin (h + 1), ι (sourceCoordinates h i) = (ser P.1 i : LaurentSeries F256)) ∧
      ∀ (f : SourceField h) (hf : GlobalPlace.RegularAt Q.place f),
        ∃ g : PowerSeries F256, ι f = (g : LaurentSeries F256) ∧
          PowerSeries.coeff 0 g = Q.evaluateRegular f hf := by
  refine ⟨(iotaRec P h le_rfl).1, fun i => iotaRec_coord P h le_rfl i (by omega), ?_⟩
  have hv : ∀ i ≤ h, Q.place.valuation
      (sourceCoordinates h i - algebraMap F256 (SourceField h) (ptc P.1 i)) < 1 := by
    intro i hi
    obtain ⟨hr, he⟩ := hQ ⟨i, by omega⟩
    rw [ptc_eq P.1 i hi]
    exact (eval_iff Q _ hr _).mp he
  obtain ⟨hC, _, hR⟩ := level P h le_rfl Q.place.valuation hv
  intro f hf
  obtain ⟨g, hg, hfg⟩ := assemble Q.place.valuation (iotaRec P h le_rfl).1 (Alev h) hC hR f hf
  exact ⟨g, hg, ((eval_iff Q f hf _).mpr hfg).symm⟩
