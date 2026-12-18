-- Prove2me | solution 1 for KDistinctLB.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:41:23.245644+00:00
-- url     : https://prove2.me/submissions/21346358-c152-4c12-999a-8a5e7bc621d4

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Theorems.hex_23.hex_a0.Thm_KDistinctLB_lemma_5_3

open Classical

open KDistinctLB

namespace KD52

variable {n q : ℕ} [NeZero q]

/-! ### Fourier preliminaries -/

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma zeta_zero : zeta q 0 = 1 := by rw [zeta_eq_std, AddChar.map_zero_eq_one]

lemma char_sum_gen {B : Type*} [Fintype B] [DecidableEq B] (σ : B → ZMod q) (hσ : σ ≠ 0) :
    ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : B → ZMod q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

lemma char_orth {B : Type*} [Fintype B] [DecidableEq B] (τ τ' : B → ZMod q) :
    ∑ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      if τ = τ' then ((q : ℂ) ^ Fintype.card B) else 0 := by
  have hterm : ∀ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      zeta q (∑ b, (τ' - τ) b * z b) := by
    intro z
    rw [star_zeta, ← zeta_add]
    congr 1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [hterm]
  by_cases h : τ = τ'
  · subst h
    simp [zeta_zero, Fintype.card_fun, ZMod.card]
  · rw [if_neg h, char_sum_gen _ (sub_ne_zero.mpr (Ne.symm h))]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]


lemma fourier_expand (φ : EuclideanSpace ℂ (Inp n q)) :
    φ = ∑ σ, (∑ y, star (KDistinctLB.fourier σ y) * φ y) • KDistinctLB.fourier σ := by
  ext x
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ = ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ y, ∑ σ : Inp n q, star (KDistinctLB.fourier σ y) * φ y * KDistinctLB.fourier σ x =
      φ y * (((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        ∑ σ : Inp n q, star (zeta q (∑ k, y k * σ k)) * zeta q (∑ k, x k * σ k)) := by
    intro y
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [KDistinctLB.fourier, PiLp.toLp_apply]
    rw [star_mul', hs]
    have e1 : ∑ k, σ k * y k = ∑ k, y k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have e2 : ∑ k, σ k * x k = ∑ k, x k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e1, e2]
    ring
  simp only [hterm, char_orth]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    have hpos : (0 : ℝ) < (q : ℝ) ^ n := by
      have := NeZero.ne q
      positivity
    have hsq : ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        (q : ℂ) ^ Fintype.card (Fin n) = 1 := by
      rw [Fintype.card_fin, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      push_cast
      have : (q : ℂ) ^ n ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    rw [hsq, mul_one]
  · intro y _ hy
    rw [if_neg hy, mul_zero, mul_zero]
  · simp

lemma coef_vanish (t : ℕ) (φ : EuclideanSpace ℂ (Inp n q)) (hφ : φ ∈ Xle n q t) (σ' : Inp n q)
    (hσ' : t < (supp σ').card) : ∑ y, star (KDistinctLB.fourier σ' y) * φ y = 0 := by
  induction hφ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨σ, hσ, rfl⟩ := hv
    have hne : σ' ≠ σ := by
      intro h
      rw [h] at hσ'
      omega
    have hterm : ∀ y, star (KDistinctLB.fourier σ' y) * KDistinctLB.fourier σ y =
        star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
          (star (zeta q (∑ k, σ' k * y k)) * zeta q (∑ k, σ k * y k)) := by
      intro y
      simp only [KDistinctLB.fourier, PiLp.toLp_apply, star_mul']
      ring
    simp only [hterm, ← Finset.mul_sum, char_orth, if_neg hne, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have : ∑ y, star (KDistinctLB.fourier σ' y) * (c * x y) =
        c * ∑ y, star (KDistinctLB.fourier σ' y) * x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    rw [this, hx, mul_zero]


/-! ### Partitions with a single pair -/

/-- `μ` has the single pair `P` and singletons elsewhere. -/
def IsPair (μ : Setoid (Fin n)) (P : Finset (Fin n)) : Prop :=
  P.card = 2 ∧ ∀ x y, μ x y ↔ (x = y ∨ (x ∈ P ∧ y ∈ P))

/-- The partition with the single pair `P`. -/
def pairSetoid (P : Finset (Fin n)) : Setoid (Fin n) where
  r x y := x = y ∨ (x ∈ P ∧ y ∈ P)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h1 h2 => by
      rcases h1 with h1 | h1
      · subst h1; exact h2
      · rcases h2 with h2 | h2
        · subst h2; exact Or.inr h1
        · exact Or.inr ⟨h1.1, h2.2⟩⟩

lemma isPair_pairSetoid (P : Finset (Fin n)) (hP : P.card = 2) : IsPair (pairSetoid P) P :=
  ⟨hP, fun _ _ => Iff.rfl⟩

lemma isPair_eq {μ ν : Setoid (Fin n)} {P : Finset (Fin n)} (h1 : IsPair μ P) (h2 : IsPair ν P) :
    μ = ν := by
  ext x y
  exact (h1.2 x y).trans (h2.2 x y).symm

lemma blk_eq_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x y : Fin n) :
    blk μ x = blk μ y ↔ (x = y ∨ (x ∈ P ∧ y ∈ P)) := by
  rw [← hμ.2 x y]
  exact Quotient.eq

lemma blockSet_mem {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x : Fin n)
    (hx : x ∈ P) : blockSet μ (blk μ x) = P := by
  ext y
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, blk_eq_iff hμ]
  constructor
  · rintro (h | h)
    · rw [h]; exact hx
    · exact h.1
  · intro hy
    exact Or.inr ⟨hy, hx⟩

lemma blockSet_nmem {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x : Fin n)
    (hx : x ∉ P) : blockSet μ (blk μ x) = {x} := by
  ext y
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, blk_eq_iff hμ,
    Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.2 hx
  · intro h
    exact Or.inl h

lemma tauOf_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (a : Fin n)
    (ha : a ∈ P) (σ : Inp n q) (τ : Quotient μ → ZMod q) :
    tauOf μ σ = τ ↔ (∀ x, x ∉ P → σ x = τ (blk μ x)) ∧ ∑ i ∈ P, σ i = τ (blk μ a) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, ?_⟩
    · have := congrFun h (blk μ x)
      simp only [tauOf, blockSet_nmem hμ x hx, Finset.sum_singleton] at this
      exact this
    · have := congrFun h (blk μ a)
      simp only [tauOf, blockSet_mem hμ a ha] at this
      exact this
  · rintro ⟨h1, h2⟩
    funext B
    obtain ⟨x, rfl⟩ := Quotient.exists_rep B
    show tauOf μ σ (blk μ x) = τ (blk μ x)
    by_cases hx : x ∈ P
    · simp only [tauOf, blockSet_mem hμ x hx]
      rw [h2]
      congr 1
      exact (blk_eq_iff hμ a x).mpr (Or.inr ⟨ha, hx⟩)
    · simp only [tauOf, blockSet_nmem hμ x hx, Finset.sum_singleton]
      exact h1 x hx

lemma kEqL_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (S : Finset (Fin n)) :
    S ∈ kEqL 2 μ ↔ P ⊆ S := by
  obtain ⟨a, b, hab, hP⟩ := Finset.card_eq_two.mp hμ.1
  have haP : a ∈ P := by rw [hP]; simp
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep B
    have hsub : S.filter (fun i => blk μ i = blk μ x) ⊆ blockSet μ (blk μ x) := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.2
    by_cases hx : x ∈ P
    · rw [blockSet_mem hμ x hx] at hsub
      have hcard : P.card ≤ (S.filter (fun i => blk μ i = blk μ x)).card := by
        rw [hμ.1]; exact hB
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      intro i hi
      rw [← heq] at hi
      exact (Finset.mem_filter.mp hi).1
    · rw [blockSet_nmem hμ x hx] at hsub
      have h1 := Finset.card_le_card hsub
      have hB' : 2 ≤ (S.filter (fun i => blk μ i = blk μ x)).card := hB
      rw [Finset.card_singleton] at h1
      omega
  · intro hPS
    refine ⟨blk μ a, ?_⟩
    have hsub : P ⊆ S.filter (fun i => blk μ i = blk μ a) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨hPS hi, (blk_eq_iff hμ i a).mpr (Or.inr ⟨hi, haP⟩)⟩
    have := Finset.card_le_card hsub
    rw [hμ.1] at this
    exact this

lemma correct_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (ρ : KSub n 2) :
    kEqCorrect 2 μ ρ ↔ ρ.1 = P := by
  obtain ⟨a, b, hab, hP⟩ := Finset.card_eq_two.mp hμ.1
  have haP : a ∈ P := by rw [hP]; simp
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep B
    have hsub : ρ.1 ⊆ blockSet μ (blk μ x) := by
      intro i hi
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hB i hi
    by_cases hx : x ∈ P
    · rw [blockSet_mem hμ x hx] at hsub
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hμ.1, ρ.2])
    · rw [blockSet_nmem hμ x hx] at hsub
      have := Finset.card_le_card hsub
      rw [ρ.2] at this
      simp at this
  · intro hρ
    refine ⟨blk μ a, fun i hi => ?_⟩
    rw [hρ] at hi
    exact (blk_eq_iff hμ i a).mpr (Or.inr ⟨hi, haP⟩)

/-- Every member of the orbit of `μ₀` has a single pair, and every pair occurs. -/
lemma isPair_base (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) :
    ∃ P, IsPair μ₀ P := by
  obtain ⟨b, hb2, hb1⟩ := h₀
  refine ⟨blockSet μ₀ b, hb2, fun x y => ?_⟩
  have hrel : μ₀ x y ↔ blk μ₀ x = blk μ₀ y := Quotient.eq.symm
  rw [hrel]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxy
    by_cases hxb : blk μ₀ x = b
    · exact Or.inr ⟨hxb, hxy ▸ hxb⟩
    · have h1 := hb1 _ hxb
      unfold blockSize at h1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hy : y ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact Or.inl (hx.trans hy.symm)
  · rintro (h | h)
    · rw [h]
    · rw [h.1, h.2]

lemma isPair_perm (π : Equiv.Perm (Fin n)) {μ : Setoid (Fin n)} {P : Finset (Fin n)}
    (hμ : IsPair μ P) : IsPair (permPart π μ) (P.map π.toEmbedding) := by
  refine ⟨by rw [Finset.card_map, hμ.1], fun x y => ?_⟩
  unfold permPart
  rw [Setoid.comap_rel, hμ.2]
  simp only [Finset.mem_map_equiv]
  constructor
  · rintro (h | h)
    · exact Or.inl (π.symm.injective h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr h

lemma orbit_isPair (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) (μ : Setoid (Fin n))
    (hμ : μ ∈ orbit μ₀) : ∃ P, IsPair μ P := by
  obtain ⟨P₀, hP₀⟩ := isPair_base μ₀ h₀
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hμ
  obtain ⟨π, rfl⟩ := hμ
  exact ⟨_, isPair_perm π hP₀⟩

lemma pair_mem_orbit (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) (P : Finset (Fin n))
    (hP : P.card = 2) : pairSetoid P ∈ orbit μ₀ := by
  obtain ⟨P₀, hP₀⟩ := isPair_base μ₀ h₀
  obtain ⟨a₀, b₀, hab₀, hP₀e⟩ := Finset.card_eq_two.mp hP₀.1
  obtain ⟨c, d, hcd, hPe⟩ := Finset.card_eq_two.mp hP
  set e := Equiv.swap a₀ c b₀ with he
  have hec : e ≠ c := by
    intro h
    have : Equiv.swap a₀ c b₀ = Equiv.swap a₀ c a₀ := by rw [← he, h, Equiv.swap_apply_left]
    exact hab₀ ((Equiv.swap a₀ c).injective this).symm
  set σ := Equiv.swap e d * Equiv.swap a₀ c with hσ
  have hσa : σ a₀ = c := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hec) hcd]
  have hσb : σ b₀ = d := by
    rw [hσ, Equiv.Perm.mul_apply, ← he, Equiv.swap_apply_left]
  have hmap : P₀.map σ.toEmbedding = P := by
    rw [hP₀e, hPe, Finset.map_insert, Finset.map_singleton]
    simp [hσa, hσb]
  have h1 := isPair_perm σ hP₀
  rw [hmap] at h1
  have := isPair_eq h1 (isPair_pairSetoid P hP)
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨σ, this⟩


lemma pairSetoid_inj {d d' : Finset (Fin n)} (hd : d.card = 2) (hd' : d'.card = 2)
    (h : pairSetoid d = pairSetoid d') : d = d' := by
  have key : ∀ (P : Finset (Fin n)), P.card = 2 → ∀ x,
      x ∈ P ↔ ∃ y, y ≠ x ∧ (pairSetoid P) x y := by
    intro P hP x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) x
      exact ⟨y, hyx, Or.inr ⟨hx, hy⟩⟩
    · rintro ⟨y, hyx, hxy⟩
      rcases hxy with hxy | hxy
      · exact absurd hxy.symm hyx
      · exact hxy.1
  ext x
  rw [key d hd x, key d' hd' x, h]

/-! ### The local alterations -/

section Alter

variable (μ₀ : Setoid (Fin n)) (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1)
  (ρ : KSub n 2) (a₀ : Fin n)

/-- `τ(B_x)`, the value of `τ` on the block of `x`. -/
def tt (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) (x : Fin n) : ZMod q :=
  p.2 (blk p.1.1 x)

/-- The new values: `v` on `e`, `0` on `ρ ∪ d`, unchanged elsewhere. -/
def fval (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) (d : Finset (Fin n))
    (e x : Fin n) : ZMod q :=
  if x = e then tt μ₀ p a₀ else if x ∈ ρ.1 ∨ x ∈ d then 0 else tt μ₀ p x

noncomputable def tauNew (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (e : Fin n) : Quotient (pairSetoid d) → ZMod q :=
  fun B => fval μ₀ ρ a₀ p d e (Quotient.out B)

noncomputable def newIdx (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (hd : d.card = 2) (e : Fin n) :
    RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q :=
  ⟨⟨pairSetoid d, pair_mem_orbit μ₀ h₀ d hd⟩, tauNew μ₀ ρ a₀ p d e⟩

noncomputable def Zset (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => x ∉ ρ.1 ∧ tt μ₀ p x = 0

noncomputable def Del (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) :
    Finset (Finset (Fin n)) :=
  (Zset μ₀ ρ p).powersetCard 2

noncomputable def Nset (t : ℕ) (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) : Finset (RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) :=
  if h : d ∈ Del μ₀ ρ p ∧ (suppB p.1.1 p.2).card ≤ t ∧ kEqCorrect 2 p.1.1 ρ then
    ρ.1.image (newIdx μ₀ h₀ ρ a₀ p d (Finset.mem_powersetCard.mp h.1).2)
  else ∅

lemma tauNew_blk (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (hd : d.card = 2) (e : Fin n) (he : e ∈ ρ.1)
    (hdρ : ∀ x ∈ d, x ∉ ρ.1) (x : Fin n) :
    tauNew μ₀ ρ a₀ p d e (blk (pairSetoid d) x) = if x ∈ d then 0 else fval μ₀ ρ a₀ p d e x := by
  have hout : blk (pairSetoid d) (Quotient.out (blk (pairSetoid d) x)) = blk (pairSetoid d) x := by
    simp only [blk, Quotient.out_eq]
  rw [blk_eq_iff (isPair_pairSetoid d hd)] at hout
  unfold tauNew
  split_ifs with hx
  · -- the representative lies in `d`
    have hm : Quotient.out (blk (pairSetoid d) x) ∈ d := by
      rcases hout with h | h
      · rw [h]; exact hx
      · exact h.1
    unfold fval
    have hne : Quotient.out (blk (pairSetoid d) x) ≠ e := fun h => hdρ _ hm (h ▸ he)
    rw [if_neg hne, if_pos (Or.inr hm)]
  · rcases hout with h | h
    · rw [h]
    · exact absurd h.2 hx


/-- Membership in `S⁻[μ, τ]` for a pair partition. -/
lemma mem_S_pair (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (P : Finset (Fin n)) (hP : IsPair p.1.1 P) (a : Fin n) (ha : a ∈ P) (σ : Inp n q) :
    σ ∈ SsetL (id p.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p.1) p.2 ↔
      (∀ x, x ∉ P → σ x = tt μ₀ p x) ∧ ∑ i ∈ P, σ i = tt μ₀ p a ∧ ¬ P ⊆ supp σ := by
  simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and, Lminus, kEqKS,
    Set.mem_compl_iff]
  have h1 : tauOf (id p.1.1) σ = p.2 ↔
      (∀ x, x ∉ P → σ x = p.2 (blk p.1.1 x)) ∧ ∑ i ∈ P, σ i = p.2 (blk p.1.1 a) :=
    tauOf_iff hP a ha σ p.2
  rw [h1, kEqL_iff hP]
  simp only [tt, and_assoc]

lemma fval_self (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (e : Fin n) : fval μ₀ ρ a₀ p d e e = tt μ₀ p a₀ := by
  simp [fval]

lemma fval_rho (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (e x : Fin n) (hx : x ∈ ρ.1) (hxe : x ≠ e) :
    fval μ₀ ρ a₀ p d e x = 0 := by
  simp [fval, hxe, hx]

lemma fval_out (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (e x : Fin n) (he : e ∈ ρ.1) (hx : x ∉ ρ.1) (hxd : x ∉ d) :
    fval μ₀ ρ a₀ p d e x = tt μ₀ p x := by
  have hxe : x ≠ e := fun h => hx (h ▸ he)
  simp [fval, hxe, hx, hxd]

/-- Membership in `S⁻[μ', τ_e]`. -/
lemma mem_S_new (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (hd : d.card = 2) (e : Fin n) (he : e ∈ ρ.1)
    (hdρ : ∀ x ∈ d, x ∉ ρ.1) (c : Fin n) (hc : c ∈ d) (σ : Inp n q) :
    σ ∈ SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hd e).1.1)
        (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hd e).1)
        (newIdx μ₀ h₀ ρ a₀ p d hd e).2 ↔
      (∀ x, x ∉ d → σ x = fval μ₀ ρ a₀ p d e x) ∧ ∑ i ∈ d, σ i = 0 ∧ ¬ d ⊆ supp σ := by
  have hP : IsPair (newIdx μ₀ h₀ ρ a₀ p d hd e).1.1 d := isPair_pairSetoid d hd
  rw [mem_S_pair μ₀ (newIdx μ₀ h₀ ρ a₀ p d hd e) d hP c hc σ]
  have h1 : ∀ x, tt μ₀ (newIdx μ₀ h₀ ρ a₀ p d hd e) x =
      if x ∈ d then 0 else fval μ₀ ρ a₀ p d e x := by
    intro x
    exact tauNew_blk μ₀ ρ a₀ p d hd e he hdρ x
  simp only [h1, if_pos hc]
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact ⟨fun x hx => by rw [h2 x hx, if_neg hx], h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨fun x hx => by rw [h2 x hx, if_neg hx], h3, h4⟩


lemma newIdx_fst (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (hd : d.card = 2) (e : Fin n) :
    (newIdx μ₀ h₀ ρ a₀ p d hd e).1.1 = pairSetoid d := rfl

/-- The local alteration inequality (5.4) with constant `2`. -/
lemma h54_lemma (t : ℕ) (α : Inp n q → ℂ) (ha₀ : a₀ ∈ ρ.1)
    (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (hpt : (suppB (id p.1.1) p.2).card ≤ t) (hpc : kEqCorrect 2 (id p.1.1) ρ)
    (d : Finset (Fin n)) (hd : d ∈ Del μ₀ ρ p) :
    ‖∑ σ ∈ SsetL (id p.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p.1) p.2, α σ‖ ^ 2 ≤
      2 * ∑ p' ∈ Nset μ₀ h₀ ρ a₀ t p d,
        ‖∑ σ ∈ SsetL (id p'.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p'.1) p'.2, α σ‖ ^ 2 := by
  obtain ⟨P, hP⟩ := orbit_isPair μ₀ h₀ p.1.1 p.1.2
  have hPρ : ρ.1 = P := (correct_iff hP ρ).mp hpc
  have hPρ' : IsPair p.1.1 ρ.1 := hPρ ▸ hP
  have hdmem := Finset.mem_powersetCard.mp hd
  have hdc : d.card = 2 := hdmem.2
  have hdZ : d ⊆ Zset μ₀ ρ p := hdmem.1
  have hdρ : ∀ x ∈ d, x ∉ ρ.1 := fun x hx => (Finset.mem_filter.mp (hdZ hx)).2.1
  have hdt : ∀ x ∈ d, tt μ₀ p x = 0 := fun x hx => (Finset.mem_filter.mp (hdZ hx)).2.2
  have hN : Nset μ₀ h₀ ρ a₀ t p d = ρ.1.image (newIdx μ₀ h₀ ρ a₀ p d hdc) := by
    unfold Nset
    rw [dif_pos ⟨hd, hpt, hpc⟩]
  rw [hN]
  obtain ⟨a, b, hab, hρab⟩ := Finset.card_eq_two.mp ρ.2
  obtain ⟨c, c', hcc', hdcc⟩ := Finset.card_eq_two.mp hdc
  have haρ : a ∈ ρ.1 := by rw [hρab]; simp
  have hbρ : b ∈ ρ.1 := by rw [hρab]; simp
  have hcd : c ∈ d := by rw [hdcc]; simp
  have hc'd : c' ∈ d := by rw [hdcc]; simp
  have hca : c ≠ a := fun h => hdρ c hcd (h ▸ haρ)
  have hcb : c ≠ b := fun h => hdρ c hcd (h ▸ hbρ)
  have hc'a : c' ≠ a := fun h => hdρ c' hc'd (h ▸ haρ)
  have hc'b : c' ≠ b := fun h => hdρ c' hc'd (h ▸ hbρ)
  have had : a ∉ d := fun h => hdρ a h haρ
  have hbd : b ∉ d := fun h => hdρ b h hbρ
  have htc : tt μ₀ p c = 0 := hdt c hcd
  have htc' : tt μ₀ p c' = 0 := hdt c' hc'd
  -- `S⁻[μ, τ]`
  have hSp : ∀ σ, σ ∈ SsetL (id p.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p.1) p.2 ↔
      (∀ x, x ≠ a → x ≠ b → σ x = tt μ₀ p x) ∧ σ a + σ b = tt μ₀ p a₀ ∧
        (σ a = 0 ∨ σ b = 0) := by
    intro σ
    rw [mem_S_pair μ₀ p ρ.1 hPρ' a₀ ha₀ σ, hρab]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.sum_pair hab,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, supp, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x hxa hxb => h1 x ⟨hxa, hxb⟩, h2, ?_⟩
      by_contra hc
      push_neg at hc
      exact h3 hc
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x hx => h1 x hx.1 hx.2, h2, ?_⟩
      rintro ⟨ha', hb'⟩
      rcases h3 with h3 | h3
      · exact ha' h3
      · exact hb' h3
  -- `S⁻[μ', τ_e]`
  have hSn : ∀ e ∈ ρ.1, ∀ σ, σ ∈ SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc e).1.1)
        (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc e).1)
        (newIdx μ₀ h₀ ρ a₀ p d hdc e).2 ↔
      (∀ x, x ≠ c → x ≠ c' → σ x = fval μ₀ ρ a₀ p d e x) ∧ σ c = 0 ∧ σ c' = 0 := by
    intro e he σ
    rw [mem_S_new μ₀ h₀ ρ a₀ p d hdc e he hdρ c hcd σ]
    rw [hdcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.sum_pair hcc',
      Finset.insert_subset_iff, Finset.singleton_subset_iff, supp, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : σ c = 0 ∨ σ c' = 0 := by
        by_contra hc
        push_neg at hc
        exact h3 hc
      refine ⟨fun x hxc hxc' => h1 x ⟨hxc, hxc'⟩, ?_, ?_⟩
      · rcases h4 with h | h
        · exact h
        · rw [h, add_zero] at h2; exact h2
      · rcases h4 with h | h
        · rw [h, zero_add] at h2; exact h2
        · exact h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x hx => h1 x hx.1 hx.2, by rw [h2, h3, add_zero], ?_⟩
      rintro ⟨h4, _⟩
      exact h4 h2
  -- values of `fval`
  have fa_a : ∀ e, fval μ₀ ρ a₀ p d e e = tt μ₀ p a₀ := fun e => fval_self μ₀ ρ a₀ p d e
  have fa_r : ∀ e x, x ∈ ρ.1 → x ≠ e → fval μ₀ ρ a₀ p d e x = 0 :=
    fun e x hx hxe => fval_rho μ₀ ρ a₀ p d e x hx hxe
  have fa_o : ∀ e x, e ∈ ρ.1 → x ≠ a → x ≠ b → x ≠ c → x ≠ c' →
      fval μ₀ ρ a₀ p d e x = tt μ₀ p x := by
    intro e x he hxa hxb hxc hxc'
    apply fval_out μ₀ ρ a₀ p d e x he
    · rw [hρab]; simp [hxa, hxb]
    · rw [hdcc]; simp [hxc, hxc']
  set v := tt μ₀ p a₀ with hvdef
  by_cases hv0 : v = 0
  · -- `v = 0`: a single altered pair
    have hall : ∀ e ∈ ρ.1, newIdx μ₀ h₀ ρ a₀ p d hdc e = newIdx μ₀ h₀ ρ a₀ p d hdc a := by
      intro e he
      unfold newIdx
      congr 1
      funext B
      unfold tauNew fval
      have hv' : tt μ₀ p a₀ = 0 := hv0
      split_ifs <;> simp_all
    rw [Finset.image_congr hall, Finset.image_const ⟨a, haρ⟩, Finset.sum_singleton]
    have hS : SsetL (id p.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p.1) p.2 =
        SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc a).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc a).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc a).2 := by
      ext σ
      rw [hSp, hSn a haρ]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hσa : σ a = 0 := by
          rcases h3 with h3 | h3
          · exact h3
          · rw [h3, add_zero, hv0] at h2; exact h2
        have hσb : σ b = 0 := by rw [hσa, zero_add, hv0] at h2; exact h2
        refine ⟨fun x hxc hxc' => ?_, by rw [h1 c hca hcb, htc], by rw [h1 c' hc'a hc'b, htc']⟩
        by_cases hxa : x = a
        · rw [hxa, hσa, fa_a, hv0]
        by_cases hxb : x = b
        · rw [hxb, hσb, fa_r a b hbρ (Ne.symm hab)]
        rw [h1 x hxa hxb, fa_o a x haρ hxa hxb hxc hxc']
      · rintro ⟨h1, h2, h3⟩
        have hσa : σ a = 0 := by rw [h1 a (Ne.symm hca) (Ne.symm hc'a), fa_a, hv0]
        have hσb : σ b = 0 := by
          rw [h1 b (Ne.symm hcb) (Ne.symm hc'b), fa_r a b hbρ (Ne.symm hab)]
        refine ⟨fun x hxa hxb => ?_, by rw [hσa, hσb, add_zero, hv0], Or.inl hσa⟩
        by_cases hxc : x = c
        · rw [hxc, h2, htc]
        by_cases hxc' : x = c'
        · rw [hxc', h3, htc']
        rw [h1 x hxc hxc', fa_o a x haρ hxa hxb hxc hxc']
    rw [hS]
    nlinarith [sq_nonneg ‖∑ σ ∈ SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc a).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc a).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc a).2, α σ‖]
  · -- `v ≠ 0`: two altered pairs
    have hne : newIdx μ₀ h₀ ρ a₀ p d hdc a ≠ newIdx μ₀ h₀ ρ a₀ p d hdc b := by
      intro h
      have h2 : tauNew μ₀ ρ a₀ p d a = tauNew μ₀ ρ a₀ p d b := by
        have := (Sigma.mk.inj_iff.mp h).2
        exact eq_of_heq this
      have h3 := congrFun h2 (blk (pairSetoid d) a)
      rw [tauNew_blk μ₀ ρ a₀ p d hdc a haρ hdρ, tauNew_blk μ₀ ρ a₀ p d hdc b hbρ hdρ,
        if_neg had, if_neg had, fa_a, fa_r b a haρ hab] at h3
      exact hv0 h3
    have hinj : Set.InjOn (newIdx μ₀ h₀ ρ a₀ p d hdc) ρ.1 := by
      intro x hx y hy hxy
      rw [hρab] at hx hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd hxy hne
      · exact absurd hxy.symm hne
      · rfl
    rw [Finset.sum_image hinj, hρab, Finset.sum_pair hab]
    have hS : SsetL (id p.1.1) (Lminus (kEqKS 2 (orbit μ₀)) p.1) p.2 =
        SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc a).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc a).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc a).2 ∪
        SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc b).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc b).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc b).2 := by
      ext σ
      rw [Finset.mem_union, hSp, hSn a haρ, hSn b hbρ]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hσc : σ c = 0 := by rw [h1 c hca hcb, htc]
        have hσc' : σ c' = 0 := by rw [h1 c' hc'a hc'b, htc']
        rcases h3 with h3 | h3
        · -- `σ a = 0`, `σ b = v`
          right
          have hσb : σ b = v := by rw [h3, zero_add] at h2; exact h2
          refine ⟨fun x hxc hxc' => ?_, hσc, hσc'⟩
          by_cases hxa : x = a
          · rw [hxa, h3, fa_r b a haρ hab]
          by_cases hxb : x = b
          · rw [hxb, hσb, fa_a]
          rw [h1 x hxa hxb, fa_o b x hbρ hxa hxb hxc hxc']
        · left
          have hσa : σ a = v := by rw [h3, add_zero] at h2; exact h2
          refine ⟨fun x hxc hxc' => ?_, hσc, hσc'⟩
          by_cases hxa : x = a
          · rw [hxa, hσa, fa_a]
          by_cases hxb : x = b
          · rw [hxb, h3, fa_r a b hbρ (Ne.symm hab)]
          rw [h1 x hxa hxb, fa_o a x haρ hxa hxb hxc hxc']
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · have hσa : σ a = v := by rw [h1 a (Ne.symm hca) (Ne.symm hc'a), fa_a]
          have hσb : σ b = 0 := by
            rw [h1 b (Ne.symm hcb) (Ne.symm hc'b), fa_r a b hbρ (Ne.symm hab)]
          refine ⟨fun x hxa hxb => ?_, by rw [hσa, hσb, add_zero], Or.inr hσb⟩
          by_cases hxc : x = c
          · rw [hxc, h2, htc]
          by_cases hxc' : x = c'
          · rw [hxc', h3, htc']
          rw [h1 x hxc hxc', fa_o a x haρ hxa hxb hxc hxc']
        · have hσa : σ a = 0 := by
            rw [h1 a (Ne.symm hca) (Ne.symm hc'a), fa_r b a haρ hab]
          have hσb : σ b = v := by rw [h1 b (Ne.symm hcb) (Ne.symm hc'b), fa_a]
          refine ⟨fun x hxa hxb => ?_, by rw [hσa, hσb, zero_add], Or.inl hσa⟩
          by_cases hxc : x = c
          · rw [hxc, h2, htc]
          by_cases hxc' : x = c'
          · rw [hxc', h3, htc']
          rw [h1 x hxc hxc', fa_o b x hbρ hxa hxb hxc hxc']
    have hdisj : Disjoint
        (SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc a).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc a).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc a).2)
        (SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc b).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc b).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc b).2) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [hSn a haρ] at h1
      rw [hSn b hbρ] at h2
      have e1 := h1.1 a (Ne.symm hca) (Ne.symm hc'a)
      have e2 := h2.1 a (Ne.symm hca) (Ne.symm hc'a)
      rw [fa_a] at e1
      rw [fa_r b a haρ hab] at e2
      exact hv0 (e1.symm.trans e2)
    rw [hS, Finset.sum_union hdisj]
    set x1 := ∑ σ ∈ SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc a).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc a).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc a).2, α σ
    set x2 := ∑ σ ∈ SsetL (id (newIdx μ₀ h₀ ρ a₀ p d hdc b).1.1)
          (Lminus (kEqKS 2 (orbit μ₀)) (newIdx μ₀ h₀ ρ a₀ p d hdc b).1)
          (newIdx μ₀ h₀ ρ a₀ p d hdc b).2, α σ
    have := norm_add_le x1 x2
    nlinarith [norm_nonneg x1, norm_nonneg x2, norm_nonneg (x1 + x2),
      sq_nonneg (‖x1‖ - ‖x2‖)]


/-- A nonzero value of `τ_e` sits outside `d` and, inside `ρ`, only at `e`. -/
lemma tauNew_ne_zero (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (d : Finset (Fin n)) (hd : d.card = 2) (e : Fin n) (he : e ∈ ρ.1)
    (hdρ : ∀ x ∈ d, x ∉ ρ.1) (x : Fin n)
    (hx : tauNew μ₀ ρ a₀ p d e (blk (pairSetoid d) x) ≠ 0) :
    x ∉ d ∧ (x ∈ ρ.1 → x = e) ∧ fval μ₀ ρ a₀ p d e x ≠ 0 := by
  rw [tauNew_blk μ₀ ρ a₀ p d hd e he hdρ x] at hx
  split_ifs at hx with hxd
  · exact absurd rfl hx
  · refine ⟨hxd, fun hxρ => ?_, hx⟩
    by_contra hxe
    exact hx (fval_rho μ₀ ρ a₀ p d e x hxρ hxe)

lemma hNP_lemma (t : ℕ) (ha₀ : a₀ ∈ ρ.1)
    (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) (d : Finset (Fin n)) :
    ∀ p' ∈ Nset μ₀ h₀ ρ a₀ t p d, (suppB (id p'.1.1) p'.2).card ≤ t := by
  intro p' hp'
  unfold Nset at hp'
  split_ifs at hp' with h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hd, hpt, hpc⟩ := h
    obtain ⟨P, hP⟩ := orbit_isPair μ₀ h₀ p.1.1 p.1.2
    have hPρ' : IsPair p.1.1 ρ.1 := (correct_iff hP ρ).mp hpc ▸ hP
    have hdmem := Finset.mem_powersetCard.mp hd
    have hdρ : ∀ x ∈ d, x ∉ ρ.1 := fun x hx => (Finset.mem_filter.mp (hdmem.1 hx)).2.1
    refine le_trans ?_ hpt
    refine Finset.card_le_card_of_injOn (fun B => blk p.1.1 (Quotient.out B)) ?_ ?_
    · intro B hB
      simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
      have hBx : B = blk (pairSetoid d) (Quotient.out B) := (Quotient.out_eq B).symm
      have hB' : tauNew μ₀ ρ a₀ p d e (blk (pairSetoid d) (Quotient.out B)) ≠ 0 := by
        rw [← hBx]; exact hB
      obtain ⟨hxd, hxe, hfx⟩ := tauNew_ne_zero μ₀ ρ a₀ p d hdmem.2 e he hdρ _ hB'
      unfold fval at hfx
      split_ifs at hfx with h1 h2
      · have : blk p.1.1 (Quotient.out B) = blk p.1.1 a₀ :=
          (blk_eq_iff hPρ' _ a₀).mpr (Or.inr ⟨h1 ▸ he, ha₀⟩)
        show p.2 (blk p.1.1 (Quotient.out B)) ≠ 0
        rw [this]
        exact hfx
      · exact absurd rfl hfx
      · exact hfx
    · intro B hB B' hB' hBB
      simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB hB'
      have hBx : B = blk (pairSetoid d) (Quotient.out B) := (Quotient.out_eq B).symm
      have hB'x : B' = blk (pairSetoid d) (Quotient.out B') := (Quotient.out_eq B').symm
      have e1 : tauNew μ₀ ρ a₀ p d e (blk (pairSetoid d) (Quotient.out B)) ≠ 0 := by
        rw [← hBx]; exact hB
      have e2 : tauNew μ₀ ρ a₀ p d e (blk (pairSetoid d) (Quotient.out B')) ≠ 0 := by
        rw [← hB'x]; exact hB'
      obtain ⟨_, hxe, _⟩ := tauNew_ne_zero μ₀ ρ a₀ p d hdmem.2 e he hdρ _ e1
      obtain ⟨_, hxe', _⟩ := tauNew_ne_zero μ₀ ρ a₀ p d hdmem.2 e he hdρ _ e2
      have hrel := (blk_eq_iff hPρ' _ _).mp hBB
      have heq : Quotient.out B = Quotient.out B' := by
        rcases hrel with h | h
        · exact h
        · rw [hxe h.1, hxe' h.2]
      rw [hBx, hB'x, heq]
  · simp at hp'

include h₀ in
lemma hK_lemma (t : ℕ) (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q)
    (hpt : (suppB (id p.1.1) p.2).card ≤ t) (hpc : kEqCorrect 2 (id p.1.1) ρ) :
    (n - 2 - t).choose 2 ≤ (Del μ₀ ρ p).card := by
  obtain ⟨P, hP⟩ := orbit_isPair μ₀ h₀ p.1.1 p.1.2
  have hPρ' : IsPair p.1.1 ρ.1 := (correct_iff hP ρ).mp hpc ▸ hP
  unfold Del
  rw [Finset.card_powersetCard]
  apply Nat.choose_le_choose
  set Bad := Finset.univ.filter (fun x => x ∉ ρ.1 ∧ tt μ₀ p x ≠ 0) with hBad
  have hBad_le : Bad.card ≤ t := by
    refine le_trans ?_ hpt
    refine Finset.card_le_card_of_injOn (fun x => blk p.1.1 x) ?_ ?_
    · intro x hx
      simp only [hBad, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact hx.2
    · intro x hx y hy hxy
      simp only [hBad, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      rcases (blk_eq_iff hPρ' x y).mp hxy with h | h
      · exact h
      · exact absurd h.1 hx.1
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ Zset μ₀ ρ p ∪ ρ.1 ∪ Bad := by
    intro x _
    simp only [Finset.mem_union, Zset, hBad, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxρ : x ∈ ρ.1
    · exact Or.inl (Or.inr hxρ)
    · by_cases hx0 : tt μ₀ p x = 0
      · exact Or.inl (Or.inl ⟨hxρ, hx0⟩)
      · exact Or.inr ⟨hxρ, hx0⟩
  have h1 := Finset.card_le_card hcover
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_union_le (Zset μ₀ ρ p ∪ ρ.1) Bad
  have h3 := Finset.card_union_le (Zset μ₀ ρ p) ρ.1
  have h4 := ρ.2
  omega

lemma hK'_lemma (t : ℕ) (ha₀ : a₀ ∈ ρ.1)
    (p' : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) :
    ∑ p ∈ Finset.univ.filter (fun p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q =>
        (suppB (id p.1.1) p.2).card ≤ t ∧ kEqCorrect 2 (id p.1.1) ρ),
      ((Del μ₀ ρ p).filter fun d => p' ∈ Nset μ₀ h₀ ρ a₀ t p d).card ≤ 1 := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_one.mpr
  rintro ⟨p₁, d₁⟩ h1 ⟨p₂, d₂⟩ h2
  rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at h1 h2
  obtain ⟨⟨_, hpt₁, hpc₁⟩, hd₁, hN₁⟩ := h1
  obtain ⟨⟨_, hpt₂, hpc₂⟩, hd₂, hN₂⟩ := h2
  have hdm₁ := Finset.mem_powersetCard.mp hd₁
  have hdm₂ := Finset.mem_powersetCard.mp hd₂
  unfold Nset at hN₁ hN₂
  rw [dif_pos ⟨hd₁, hpt₁, hpc₁⟩] at hN₁
  rw [dif_pos ⟨hd₂, hpt₂, hpc₂⟩] at hN₂
  obtain ⟨e₁, he₁, hp₁⟩ := Finset.mem_image.mp hN₁
  obtain ⟨e₂, he₂, hp₂⟩ := Finset.mem_image.mp hN₂
  -- the pair of `μ'` determines `d`
  have hdd : d₁ = d₂ := by
    apply pairSetoid_inj hdm₁.2 hdm₂.2
    have := congrArg (fun r => r.1.1) (hp₁.trans hp₂.symm)
    exact this
  subst hdd
  -- the partitions agree
  obtain ⟨P₁, hP₁⟩ := orbit_isPair μ₀ h₀ p₁.1.1 p₁.1.2
  obtain ⟨P₂, hP₂⟩ := orbit_isPair μ₀ h₀ p₂.1.1 p₂.1.2
  have hρ₁ : IsPair p₁.1.1 ρ.1 := (correct_iff hP₁ ρ).mp hpc₁ ▸ hP₁
  have hρ₂ : IsPair p₂.1.1 ρ.1 := (correct_iff hP₂ ρ).mp hpc₂ ▸ hP₂
  have hdρ : ∀ x ∈ d₁, x ∉ ρ.1 := fun x hx => (Finset.mem_filter.mp (hdm₁.1 hx)).2.1
  have hdt₁ : ∀ x ∈ d₁, tt μ₀ p₁ x = 0 := fun x hx => (Finset.mem_filter.mp (hdm₁.1 hx)).2.2
  have hdt₂ : ∀ x ∈ d₁, tt μ₀ p₂ x = 0 := fun x hx => (Finset.mem_filter.mp (hdm₂.1 hx)).2.2
  have hT : tauNew μ₀ ρ a₀ p₁ d₁ e₁ = tauNew μ₀ ρ a₀ p₂ d₁ e₂ := by
    have h12 := hp₁.trans hp₂.symm
    exact eq_of_heq (Sigma.mk.inj_iff.mp h12).2
  obtain ⟨a, b, hab, hρab⟩ := Finset.card_eq_two.mp ρ.2
  have haρ : a ∈ ρ.1 := by rw [hρab]; simp
  have hbρ : b ∈ ρ.1 := by rw [hρab]; simp
  -- the total value on `ρ`
  have hsum : ∀ (p : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) (e : Fin n),
      e ∈ ρ.1 → fval μ₀ ρ a₀ p d₁ e a + fval μ₀ ρ a₀ p d₁ e b = tt μ₀ p a₀ := by
    intro p e he
    rw [hρab] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [fval_self, fval_rho μ₀ ρ a₀ p d₁ e b hbρ (Ne.symm hab), add_zero]
    · rw [fval_self, fval_rho μ₀ ρ a₀ p d₁ e a haρ hab, zero_add]
  have had : a ∉ d₁ := fun h => hdρ a h haρ
  have hbd : b ∉ d₁ := fun h => hdρ b h hbρ
  have hv : tt μ₀ p₁ a₀ = tt μ₀ p₂ a₀ := by
    rw [← hsum p₁ e₁ he₁, ← hsum p₂ e₂ he₂]
    have ha1 := tauNew_blk μ₀ ρ a₀ p₁ d₁ hdm₁.2 e₁ he₁ hdρ a
    have ha2 := tauNew_blk μ₀ ρ a₀ p₂ d₁ hdm₁.2 e₂ he₂ hdρ a
    have hb1 := tauNew_blk μ₀ ρ a₀ p₁ d₁ hdm₁.2 e₁ he₁ hdρ b
    have hb2 := tauNew_blk μ₀ ρ a₀ p₂ d₁ hdm₁.2 e₂ he₂ hdρ b
    rw [if_neg had] at ha1 ha2
    rw [if_neg hbd] at hb1 hb2
    rw [← ha1, ← ha2, ← hb1, ← hb2, hT]
  have htt : ∀ x, tt μ₀ p₁ x = tt μ₀ p₂ x := by
    intro x
    by_cases hxd : x ∈ d₁
    · rw [hdt₁ x hxd, hdt₂ x hxd]
    by_cases hxρ : x ∈ ρ.1
    · have e1 : blk p₁.1.1 x = blk p₁.1.1 a₀ := (blk_eq_iff hρ₁ x a₀).mpr (Or.inr ⟨hxρ, ha₀⟩)
      have e2 : blk p₂.1.1 x = blk p₂.1.1 a₀ := (blk_eq_iff hρ₂ x a₀).mpr (Or.inr ⟨hxρ, ha₀⟩)
      unfold tt at hv ⊢
      rw [e1, e2]
      exact hv
    · have h1 := tauNew_blk μ₀ ρ a₀ p₁ d₁ hdm₁.2 e₁ he₁ hdρ x
      have h2 := tauNew_blk μ₀ ρ a₀ p₂ d₁ hdm₁.2 e₂ he₂ hdρ x
      rw [if_neg hxd, fval_out μ₀ ρ a₀ p₁ d₁ e₁ x he₁ hxρ hxd] at h1
      rw [if_neg hxd, fval_out μ₀ ρ a₀ p₂ d₁ e₂ x he₂ hxρ hxd] at h2
      rw [← h1, ← h2, hT]
  -- conclude
  obtain ⟨μ₁, τ₁⟩ := p₁
  obtain ⟨μ₂, τ₂⟩ := p₂
  have hμ : μ₁ = μ₂ := Subtype.ext (isPair_eq hρ₁ hρ₂)
  subst hμ
  have hτ : τ₁ = τ₂ := by
    funext B
    obtain ⟨x, rfl⟩ := Quotient.exists_rep B
    exact htt x
  subst hτ
  rfl

end Alter


lemma Mrho_contr {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (ρ : R) (v : EuclideanSpace ℂ I) :
    ‖app (P.Mrho ρ) v‖ ≤ ‖v‖ := by
  have h : ∀ j, ‖app (P.Mrho ρ) v j‖ ≤ ‖v j‖ := by
    intro j
    rw [app_apply]
    simp only [HiddenProblem.Mrho, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      split_ifs <;> simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  have h2 : ‖app (P.Mrho ρ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

lemma kEqKS_isKS (μ₀ : Setoid (Fin n)) : IsKnowledgeSystem (kEqKS 2 (orbit μ₀)) := by
  intro μ
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    simp at hB
  · rintro S S' hSS' ⟨B, hB⟩
    exact ⟨B, hB.trans (Finset.card_le_card (Finset.filter_subset_filter _ hSS'))⟩

end KD52

open KD52 in
/-- **Theorem 5.2** (Element Distinctness, anti-concentration; arXiv:2604.05133v2, p. 29). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q],
      ∀ μ₀ : Setoid (Fin n), (∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) →
      ∀ t : ℕ, 2 * t ≤ n → ∀ (ρ : KSub n 2), ∀ φ ∈ Xle n q t,
        ‖app ((kEqOrbit (q := q) 2 μ₀).Mrho ρ)
            (app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ)‖ ≤
          C / n * ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ := by
  refine ⟨16, by norm_num, ?_⟩
  intro n q _ μ₀ h₀ t ht ρ φ hφ
  have hn2 : 2 ≤ n := by
    obtain ⟨b, hb, _⟩ := h₀
    have := Finset.card_le_univ (blockSet μ₀ b)
    unfold blockSize at hb
    rw [hb, Fintype.card_fin] at this
    exact this
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hn : n < 16
  · have h1 := Mrho_contr (kEqOrbit (q := q) 2 μ₀) ρ
      (app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ)
    have h2 : (1 : ℝ) ≤ 16 / n := by
      rw [le_div_iff₀ hnR]
      have : (n : ℝ) < 16 := by exact_mod_cast hn
      linarith
    calc _ ≤ ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ := h1
      _ = 1 * ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ :=
          (one_mul _).symm
      _ ≤ 16 / n * ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · push_neg at hn
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ ρ.1 := Finset.card_pos.mp (by rw [ρ.2]; norm_num)
    set α : Inp n q → ℂ := fun σ => ∑ y, star (KDistinctLB.fourier σ y) * φ y with hαdef
    have hα : ∀ σ, t < (supp σ).card → α σ = 0 := fun σ hσ => coef_vanish t φ hφ σ hσ
    have hφe : φ = ∑ σ, α σ • KDistinctLB.fourier σ := fourier_expand φ
    have h53 := lemma_5_3 (q := q) (orbit μ₀) id (kEqCorrect 2) ρ (kEqKS 2 (orbit μ₀))
      (kEqKS_isKS μ₀) t α hα 2 (by norm_num) (Del μ₀ ρ) (Nset μ₀ h₀ ρ a₀ t)
      (fun p d => hNP_lemma μ₀ h₀ ρ a₀ t ha₀ p d)
      (fun p hpt hpc d hd => h54_lemma μ₀ h₀ ρ a₀ t α ha₀ p hpt hpc d hd)
      ((n - 2 - t).choose 2) 1
      (fun p hpt hpc => hK_lemma μ₀ h₀ ρ t p hpt hpc)
      (fun p' => hK'_lemma μ₀ h₀ ρ a₀ t ha₀ p')
    rw [← hφe] at h53
    change ((n - 2 - t).choose 2 : ℝ) *
        ‖app ((kEqOrbit (q := q) 2 μ₀).Mrho ρ)
          (app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ)‖ ^ 2 ≤
      2 * ((1 : ℕ) : ℝ) * ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ ^ 2
      at h53
    rw [Nat.cast_one, mul_one] at h53
    set X := ‖app ((kEqOrbit (q := q) 2 μ₀).Mrho ρ)
          (app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ)‖ with hX
    set Y := ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ with hY
    -- the size of `K`
    have hm : (3 * n : ℝ) / 8 ≤ ((n - 2 - t : ℕ) : ℝ) := by
      have h1 : 3 * n ≤ 8 * (n - 2 - t) := by omega
      have h2 : ((3 * n : ℕ) : ℝ) ≤ ((8 * (n - 2 - t) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hK : (3 : ℝ) * n ^ 2 / 64 ≤ ((n - 2 - t).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hKpos : (0 : ℝ) < ((n - 2 - t).choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hK
    have hX0 : 0 ≤ X := norm_nonneg _
    have hY0 : 0 ≤ Y := norm_nonneg _
    have hsq : X ^ 2 ≤ (16 / n * Y) ^ 2 := by
      have e1 : (16 / n * Y) ^ 2 = 256 / n ^ 2 * Y ^ 2 := by ring
      rw [e1]
      have hXK : X ^ 2 ≤ 2 * Y ^ 2 / ((n - 2 - t).choose 2 : ℝ) := by
        rw [le_div_iff₀ hKpos]
        linarith
      refine hXK.trans ?_
      rw [div_le_iff₀ hKpos]
      have hn2' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have : 256 / (n : ℝ) ^ 2 * Y ^ 2 * ((n - 2 - t).choose 2 : ℝ) ≥
          256 / (n : ℝ) ^ 2 * Y ^ 2 * ((3 : ℝ) * n ^ 2 / 64) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      have e2 : 256 / (n : ℝ) ^ 2 * Y ^ 2 * ((3 : ℝ) * n ^ 2 / 64) = 12 * Y ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg Y]
    have hZ0 : (0 : ℝ) ≤ 16 / n * Y := mul_nonneg (div_nonneg (by norm_num) hnR.le) hY0
    exact (pow_le_pow_iff_left₀ hX0 hZ0 two_ne_zero).mp hsq
