-- Prove2me | solution 1 for QaryBPQM.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:19.844487+00:00
-- url     : https://prove2.me/submissions/30646949-ce14-41bb-a9d8-cfb602abb60c

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

open QaryBPQM Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

namespace L7

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma sqrt_q_sq (q : ℕ) : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

lemma fourier_inner (q : ℕ) [NeZero q] (j j' : ZMod q) :
    ⟪fourierVec q j, fourierVec q j'⟫_ℂ = if j = j' then 1 else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [PiLp.inner_apply]
  simp only [fourierVec, fourierFn, PiLp.toLp_apply, RCLike.inner_apply]
  have h1 : ∀ i : ZMod q, rou q (i * j') / ((Real.sqrt q : ℝ) : ℂ) *
      conj (rou q (i * j) / ((Real.sqrt q : ℝ) : ℂ)) = (1 / (q : ℂ)) * rou q ((j' - j) * i) := by
    intro i
    rw [map_div₀, Complex.conj_ofReal, rou_conj, div_mul_div_comm, ← rou_add, sqrt_q_sq]
    rw [show i * j' + -(i * j) = (j' - j) * i by ring]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_rou]
  by_cases h : j = j'
  · subst h; simp [hq0]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg h, mul_zero]

lemma inner_fourier_sum (q : ℕ) [NeZero q] (a b : ZMod q → ℂ) :
    ⟪∑ j, a j • fourierVec q j, ∑ k, b k • fourierVec q k⟫_ℂ = ∑ j, conj (a j) * b j := by
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, fourier_inner]
  simp [mul_ite]

lemma canon_gram (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (hlam : ∀ j, 0 ≤ lam j) (u u' : ZMod q) :
    ⟪canonState lam u, canonState lam u'⟫_ℂ =
      (1 / (q : ℂ)) * ∑ j, (lam j : ℂ) * rou q ((u - u') * j) := by
  unfold canonState
  rw [inner_fourier_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, rou_conj, neg_neg]
  have hs : ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) = (lam j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam j)]
  have hq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast this.ne'
  have hrou : rou q (u * j) * rou q (-(u' * j)) = rou q ((u - u') * j) := by
    rw [← rou_add]; congr 1; ring
  calc ((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (u * j) / ((Real.sqrt q : ℝ) : ℂ) *
        (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(u' * j)) / ((Real.sqrt q : ℝ) : ℂ))
      = (((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) *
          (rou q (u * j) * rou q (-(u' * j))) /
          (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) := by
        field_simp
    _ = 1 / (q : ℂ) * ((lam j : ℂ) * rou q ((u - u') * j)) := by
        rw [hs, hrou, sqrt_q_sq]; ring

lemma partA (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) :
    IsSymPSC (canonState lam) ∧ HasEigenList (canonState lam) lam := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hG := canon_gram q lam hlam.1
  refine ⟨⟨fun u => ?_, fun i j => ?_⟩, fun m => ?_⟩
  · have h1 := hG u u
    rw [inner_self_eq_norm_sq_to_K, sub_self] at h1
    simp only [zero_mul, rou_zero, mul_one] at h1
    have h2 : ((∑ j, lam j : ℝ) : ℂ) = (q : ℂ) := by exact_mod_cast hlam.2
    push_cast at h2
    rw [h2, one_div, inv_mul_cancel₀ hq0] at h1
    have h3 : ‖canonState lam u‖ ^ 2 = 1 := by
      have h5 : ((‖canonState lam u‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h1
      exact Complex.ofReal_injective h5
    have h4 := norm_nonneg (canonState lam u)
    nlinarith [h3, h4]
  · simp only [gram]
    rw [hG, hG]
    congr 2
    funext k
    congr 2
    ring
  · simp only [eigenList, gram]
    simp_rw [hG, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ j k : ZMod q, 1 / (q : ℂ) * ((lam j : ℂ) * rou q ((0 - k) * j)) * rou q (k * m) =
        (1 / (q : ℂ) * (lam j : ℂ)) * rou q ((m - j) * k) := by
      intro j k
      rw [mul_assoc, mul_assoc, ← rou_add]
      rw [show (0 - k) * j + k * m = (m - j) * k by ring]
      ring
    simp_rw [h1, ← Finset.mul_sum, sum_rou, sub_eq_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    field_simp

/-- Eigen list entries are `‖Σ_b ω^{bm} ψ_b‖² / q`, hence nonnegative. -/
lemma eigen_nonneg (q : ℕ) [NeZero q] {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) (m : ZMod q) :
    0 ≤ lam m := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set w : EuclideanSpace ℂ ι := ∑ b, rou q (b * m) • ψ b with hw
  have hcirc : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = gram ψ 0 (b - a) := fun a b => hψ.2 a b
  have key : ⟪w, w⟫_ℂ = (q : ℂ) * ((lam m : ℝ) : ℂ) := by
    rw [hlam m, hw, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, hcirc, rou_conj]
    have h1 : ∀ a b : ZMod q, rou q (-(a * m)) * (rou q (b * m) * gram ψ 0 (b - a)) =
        gram ψ 0 (b - a) * rou q ((b - a) * m) := by
      intro a b
      rw [← mul_assoc, ← rou_add, show -(a * m) + b * m = (b - a) * m by ring]
      ring
    simp_rw [h1]
    have h2 : ∀ a : ZMod q, ∑ b : ZMod q, gram ψ 0 (b - a) * rou q ((b - a) * m) =
        eigenList (gram ψ) m := by
      intro a
      exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
    simp_rw [h2]
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [inner_self_eq_norm_sq_to_K] at key
  have h3 : ((‖w‖ ^ 2 : ℝ) : ℂ) = (((q : ℝ) * lam m : ℝ) : ℂ) := by push_cast; exact key
  have h4 := Complex.ofReal_injective h3
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  by_contra hneg
  push Not at hneg
  have : (q : ℝ) * lam m < 0 := mul_neg_of_pos_of_neg hqpos hneg
  nlinarith [sq_nonneg ‖w‖]

/-- Lemma 6: the eigen list sums to `q`. -/
lemma eigen_sum (q : ℕ) [NeZero q] {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ) (hψ : IsSymPSC ψ)
    (hlam : HasEigenList ψ lam) : ∑ u : ZMod q, lam u = q := by
  have hC : ((∑ u : ZMod q, lam u : ℝ) : ℂ) = (q : ℂ) := by
    have hl : ∀ m, ((lam m : ℝ) : ℂ) = eigenList (gram ψ) m := hlam
    push_cast
    simp only [hl, eigenList]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_rou]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h00 : gram ψ 0 0 = 1 := by
      simp only [gram]
      rw [inner_self_eq_norm_sq_to_K, hψ.1 0]
      simp
    rw [h00, one_mul]
  exact_mod_cast hC

/-- Lemma 19: the first row of a matrix from its eigen list. -/
lemma first_row (q : ℕ) [NeZero q] (G : Matrix (ZMod q) (ZMod q) ℂ) (i : ZMod q) :
    G 0 i = (1 / (q : ℂ)) * ∑ j : ZMod q, eigenList G j * rou q (-(i * j)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have key : ∑ j : ZMod q, eigenList G j * rou q (-(i * j))
      = ∑ k : ZMod q, G 0 k * ∑ j : ZMod q, rou q ((k - i) * j) := by
    simp only [eigenList, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_assoc, ← rou_add]
    congr 2
    ring
  rw [key]
  simp only [sum_rou, mul_ite, mul_zero, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

/-- Two symmetric PSCs with the same eigen list have the same Gram matrix. -/
lemma gram_eq (q : ℕ) [NeZero q] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (ψ : ZMod q → EuclideanSpace ℂ ι) (ψ' : ZMod q → EuclideanSpace ℂ ι') (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hψ' : IsSymPSC ψ') (hl : HasEigenList ψ lam) (hl' : HasEigenList ψ' lam)
    (a b : ZMod q) : ⟪ψ a, ψ b⟫_ℂ = ⟪ψ' a, ψ' b⟫_ℂ := by
  have h1 : ⟪ψ a, ψ b⟫_ℂ = gram ψ 0 (b - a) := hψ.2 a b
  have h2 : ⟪ψ' a, ψ' b⟫_ℂ = gram ψ' 0 (b - a) := hψ'.2 a b
  rw [h1, h2, first_row q (gram ψ) (b - a), first_row q (gram ψ') (b - a)]
  congr 2
  funext j
  rw [← hl j, ← hl' j]

/-- Equal Gram matrices give a linear isometry on the span of the outputs. -/
lemma iso_of_gram (q : ℕ) [NeZero q] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (ψ : ZMod q → EuclideanSpace ℂ ι) (φ : ZMod q → EuclideanSpace ℂ ι')
    (h : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = ⟪φ a, φ b⟫_ℂ) : IsoEquivPSC ψ φ := by
  classical
  have hnorm : ∀ c : ZMod q → ℂ, ‖∑ i, c i • φ i‖ = ‖∑ i, c i • ψ i‖ := by
    intro c
    have e : ⟪∑ i, c i • φ i, ∑ i, c i • φ i⟫_ℂ = ⟪∑ i, c i • ψ i, ∑ i, c i • ψ i⟫_ℂ := by
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e2 : ((‖∑ i, c i • φ i‖ ^ 2 : ℝ) : ℂ) = ((‖∑ i, c i • ψ i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact e
    have e3 := Complex.ofReal_injective e2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e3
  have wd : ∀ c c' : ZMod q → ℂ, ∑ i, c i • ψ i = ∑ i, c' i • ψ i →
      ∑ i, c i • φ i = ∑ i, c' i • φ i := by
    intro c c' hc
    have h0 : ∑ i, (c - c') i • ψ i = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc, sub_self]
    have h1 := hnorm (c - c')
    rw [h0, norm_zero, norm_eq_zero] at h1
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] at h1
    exact sub_eq_zero.mp h1
  let S := Submodule.span ℂ (Set.range ψ)
  have hex : ∀ y : S, ∃ c : ZMod q → ℂ, ∑ i, c i • ψ i = (y : EuclideanSpace ℂ ι) := fun y =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp y.2
  let coef : S → ZMod q → ℂ := fun y => (hex y).choose
  have hcoef : ∀ y, ∑ i, coef y i • ψ i = (y : EuclideanSpace ℂ ι) := fun y => (hex y).choose_spec
  let V : S →ₗᵢ[ℂ] EuclideanSpace ℂ ι' :=
    { toFun := fun y => ∑ i, coef y i • φ i
      map_add' := fun y1 y2 => by
        have := wd (coef (y1 + y2)) (coef y1 + coef y2) (by
          rw [hcoef]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcoef]
          rfl)
        rw [this]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        have := wd (coef (r • y)) (r • coef y) (by
          rw [hcoef]
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hcoef]
          rfl)
        simp only [RingHom.id_apply]
        rw [this]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      norm_map' := fun y => by
        show ‖∑ i, coef y i • φ i‖ = ‖y‖
        rw [hnorm, hcoef]
        rfl }
  refine ⟨V, fun u => ?_⟩
  show ∑ i, coef _ i • φ i = φ u
  have := wd (coef ⟨ψ u, Submodule.subset_span ⟨u, rfl⟩⟩) (Pi.single u 1) (by
    rw [hcoef]
    simp [Pi.single_apply])
  rw [this]
  simp [Pi.single_apply]

end L7

/-- arXiv:2601.21330v1, Lemma 7: symmetric q-ary pure-state channels are determined up to
isometric equivalence by their eigen list. -/
theorem solution {q : ℕ} [NeZero q] (_hq : 2 ≤ q) :
    (∀ lam : ZMod q → ℝ, IsEigenListVec lam →
      IsSymPSC (canonState lam) ∧ HasEigenList (canonState lam) lam) ∧
    (∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (ψ : ZMod q → EuclideanSpace ℂ ι)
      (ψ' : ZMod q → EuclideanSpace ℂ ι') (lam : ZMod q → ℝ),
      IsSymPSC ψ → IsSymPSC ψ' → HasEigenList ψ lam → HasEigenList ψ' lam →
      IsEigenListVec lam ∧ IsoEquivPSC ψ ψ' ∧ IsoEquivPSC ψ (canonState lam)) := by
  refine ⟨fun lam hlam => L7.partA q lam hlam, ?_⟩
  intro ι ι' _ _ ψ ψ' lam hψ hψ' hl hl'
  have hvec : IsEigenListVec lam :=
    ⟨fun j => L7.eigen_nonneg q ψ lam hψ hl j, L7.eigen_sum q ψ lam hψ hl⟩
  obtain ⟨hc1, hc2⟩ := L7.partA q lam hvec
  exact ⟨hvec, L7.iso_of_gram q ψ ψ' (L7.gram_eq q ψ ψ' lam hψ hψ' hl hl'),
    L7.iso_of_gram q ψ (canonState lam) (L7.gram_eq q ψ (canonState lam) lam hψ hc1 hl hc2)⟩
