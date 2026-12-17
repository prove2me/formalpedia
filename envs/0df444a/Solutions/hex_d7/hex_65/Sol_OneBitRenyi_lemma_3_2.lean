-- Prove2me | solution 1 for OneBitRenyi.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:39:25.949026+00:00
-- url     : https://prove2.me/submissions/6912bfab-45c0-45d4-91d9-492d3f413045

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi
/-- Nonzero roots of `X^k * p` are the nonzero roots of `p` (for monic `p`). -/
private lemma obr_filter_roots_Xpow (k : ℕ) (p : Polynomial ℂ) (hp : p.Monic) :
    (Polynomial.X ^ k * p).roots.filter (· ≠ 0) = p.roots.filter (· ≠ 0) := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp.ne_zero),
    Polynomial.roots_X_pow, Multiset.filter_add]
  have : Multiset.filter (fun x : ℂ => x ≠ 0) (k • ({0} : Multiset ℂ)) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    rw [Multiset.mem_nsmul] at ha
    simp [Multiset.mem_singleton.mp ha.2]
  rw [this, zero_add]

/-- `M M†` and `(M† M)ᵀ` have the same nonzero eigenvalues with multiplicity. -/
private lemma obr_roots_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    (M * Mᴴ).charpoly.roots.filter (· ≠ 0) = ((Mᴴ * M)ᵀ).charpoly.roots.filter (· ≠ 0) := by
  rw [Matrix.charpoly_transpose]
  have h := Matrix.charpoly_mul_comm' M Mᴴ
  rw [← obr_filter_roots_Xpow (Fintype.card n) _ (Matrix.charpoly_monic _), h,
    obr_filter_roots_Xpow _ _ (Matrix.charpoly_monic _)]

/-- The two reductions of a (not necessarily normalized) pure state under any `W`. -/
private lemma obr_reductions {H K L : Type*} [Fintype H] [Fintype K] [DecidableEq K] [Fintype L]
    [DecidableEq L] (W : Matrix (K × L) H ℂ) (x : H → ℂ) :
    (ptraceSnd (W * pureState x * Wᴴ)).charpoly.roots.filter (· ≠ 0) =
      (ptraceFst (W * pureState x * Wᴴ)).charpoly.roots.filter (· ≠ 0) := by
  let M : Matrix K L ℂ := Matrix.of fun a c => (W *ᵥ x) (a, c)
  have hent : ∀ p q, (W * pureState x * Wᴴ) p q = (W *ᵥ x) p * star ((W *ᵥ x) q) := by
    intro p q
    rw [pureState, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
      Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ptraceSnd (W * pureState x * Wᴴ) = M * Mᴴ := by
    ext a b
    simp only [ptraceSnd, Matrix.of_apply, hent, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  have h2 : ptraceFst (W * pureState x * Wᴴ) = (Mᴴ * M)ᵀ := by
    ext a b
    simp only [ptraceFst, Matrix.of_apply, hent, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, M]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [h1, h2, obr_roots_eq]

private lemma obr_swap_in {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (g : α → β → γ → ℂ) : ∑ x, ∑ s, ∑ t, g x s t = ∑ s, ∑ t, ∑ x, g x s t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]

private lemma obr_reorder6 {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → α → α → β → β → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ t, ∑ s, F a b c e t s) =
      ∑ s, ∑ t, ∑ b, ∑ e, ∑ a, ∑ c, F a b c e t s := by
  calc (∑ a, ∑ b, ∑ c, ∑ e, ∑ t, ∑ s, F a b c e t s)
      = ∑ a, ∑ b, ∑ c, ∑ t, ∑ s, ∑ e, F a b c e t s := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => obr_swap_in _)))
    _ = ∑ a, ∑ b, ∑ t, ∑ s, ∑ c, ∑ e, F a b c e t s := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => obr_swap_in _))
    _ = ∑ a, ∑ t, ∑ s, ∑ b, ∑ c, ∑ e, F a b c e t s := by
        refine Finset.sum_congr rfl (fun a _ => obr_swap_in _)
    _ = ∑ t, ∑ s, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e t s := obr_swap_in _
    _ = ∑ s, ∑ t, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e t s := Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ b, ∑ a, ∑ c, ∑ e, F a b c e t s := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => Finset.sum_comm))
    _ = ∑ s, ∑ t, ∑ b, ∑ a, ∑ e, ∑ c, F a b c e t s := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
          Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))))
    _ = ∑ s, ∑ t, ∑ b, ∑ e, ∑ a, ∑ c, F a b c e t s := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
          Finset.sum_congr rfl (fun b _ => Finset.sum_comm)))

/-- **Lemma 3.2** (complementary reductions of a pure state), arXiv:2609.18747v1, p. 7. Let
`V : H → K ⊗ L` be an isometry (`V* V = I`), `E(X) = Tr_L(V X V*)` and `Φ(X) = Tr_K(V X V*)`. For
every unit vector `x ∈ H`, `E(|x⟩⟨x|)` and `Φ(|x⟩⟨x|)` have the same nonzero eigenvalues, including
multiplicities; the same holds for `(E ⊗ E)(|y⟩⟨y|)` and `(Φ ⊗ Φ)(|y⟩⟨y|)` for every unit
`y ∈ H ⊗ H` (the two-copy channels of `V^{⊗2}`). Eigenvalues with multiplicity are the roots of the
characteristic polynomial. -/
theorem solution {h k l : Type*} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] (V : Matrix (k × l) h ℂ) (hV : Vᴴ * V = 1) :
    let E : Matrix h h ℂ → Matrix k k ℂ := fun X => ptraceSnd (V * X * Vᴴ)
    let Φ : Matrix h h ℂ → Matrix l l ℂ := fun X => ptraceFst (V * X * Vᴴ)
    (∀ x : h → ℂ, star x ⬝ᵥ x = 1 →
      (E (pureState x)).charpoly.roots.filter (· ≠ 0) =
        (Φ (pureState x)).charpoly.roots.filter (· ≠ 0)) ∧
    (∀ y : h × h → ℂ, star y ⬝ᵥ y = 1 →
      (tensorMap E E (pureState y)).charpoly.roots.filter (· ≠ 0) =
        (tensorMap Φ Φ (pureState y)).charpoly.roots.filter (· ≠ 0)) := by
  intro E Φ
  refine ⟨fun x _ => obr_reductions V x, fun y _ => ?_⟩
  let W : Matrix ((k × k) × (l × l)) (h × h) ℂ := fun p q => V (p.1.1, p.2.1) q.1 * V (p.1.2, p.2.2) q.2
  have hEab : ∀ a b, E (Matrix.single a b 1) =
      Matrix.of fun i j => ∑ s, V (i, s) a * star (V (j, s) b) := by
    intro a b
    ext i j
    simp only [E, ptraceSnd, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul]
  have hE : tensorMap E E (pureState y) = ptraceSnd (W * pureState y * Wᴴ) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    rw [tensorMap]
    simp only [hEab, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, smul_eq_mul]
    rw [ptraceSnd, Matrix.of_apply, Fintype.sum_prod_type]
    simp only [pureState, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
      Matrix.vecMulVec_apply, Pi.star_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, W, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [obr_reorder6]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))))
    ring
  have hΦab : ∀ a b, Φ (Matrix.single a b 1) =
      Matrix.of fun t u => ∑ i, V (i, t) a * star (V (i, u) b) := by
    intro a b
    ext t u
    simp only [Φ, ptraceFst, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
      Finset.sum_ite_eq, ite_mul]
  have hΦ : tensorMap Φ Φ (pureState y) = ptraceFst (W * pureState y * Wᴴ) := by
    ext ⟨t, t'⟩ ⟨u, u'⟩
    rw [tensorMap]
    simp only [hΦab, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, smul_eq_mul]
    rw [ptraceFst, Matrix.of_apply, Fintype.sum_prod_type]
    simp only [pureState, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
      Matrix.vecMulVec_apply, Pi.star_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, W, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [obr_reorder6]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))))
    ring
  rw [hE, hΦ]
  exact obr_reductions W y

