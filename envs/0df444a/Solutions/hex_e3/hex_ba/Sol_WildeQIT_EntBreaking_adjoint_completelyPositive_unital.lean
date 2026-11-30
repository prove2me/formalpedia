-- Prove2me | solution 1 for WildeQIT.EntBreaking.adjoint_completelyPositive_unital
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:08:19.50155+00:00
-- url     : https://prove2.me/submissions/f78fe95a-b173-49f1-8152-09a2f9cecc7a

import Definitions.hex_18.hex_82.Def_WildeQIT_EntBreaking_IsAdjointMap
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCK
open Matrix
open scoped ComplexOrder
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]

theorem idT_kraus {ι R : Type} [Fintype ι] [Fintype R] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) [DecidableEq R] (X : Matrix (R × a) (R × a) ℂ) :
    QAlgorithms.idTensorSuperop (R := R) N X
      = ∑ l, (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0) * X
          * (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0).conjTranspose := by
  ext ⟨r, j⟩ ⟨r', j'⟩
  show N (Matrix.of fun i i' => X (r, i) (r', i')) j j' = _
  rw [hV, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  set W := (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0) with hW
  have left : ∀ (q : R × a), (W * X) (r, j) q = ∑ i, V l j i * X (r, i) q := by
    intro q
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · exact Finset.sum_congr rfl (fun i _ => by simp [hW])
    · intro s _ hs
      exact Finset.sum_eq_zero (fun i _ => by simp [hW, Ne.symm hs])
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [left, Matrix.mul_apply]
    congr 1
    simp [hW, Matrix.conjTranspose_apply]
  · intro s _ hs
    refine Finset.sum_eq_zero (fun i' _ => ?_)
    simp [hW, Matrix.conjTranspose_apply, Ne.symm hs]
  · intro h; exact absurd (Finset.mem_univ r') h

theorem cp_of_kraus {ι : Type} [Fintype ι] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) :
    QAlgorithms.Entanglement.IsCompletelyPositive N := by
  intro r X hX
  rw [idT_kraus N V hV]
  exact Matrix.posSemidef_sum _ (fun l _ => hX.mul_mul_conjTranspose_same _)

theorem tr_pair (M M' : Matrix a a ℂ) (h : ∀ X : Matrix a a ℂ, (M * X).trace = (M' * X).trace) : M = M' := by
  ext i j
  have := h (Matrix.single j i 1)
  rwa [Matrix.trace_mul_single, Matrix.trace_mul_single, MulOpposite.op_one, one_smul, one_smul] at this

theorem tr_kraus {ι : Type} [Fintype ι] (V : ι → Matrix b a ℂ) (X : Matrix a a ℂ) (Y : Matrix b b ℂ) :
    (Y * ∑ l, V l * X * (V l).conjTranspose).trace = ((∑ l, (V l).conjTranspose * Y * V l) * X).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show Y * (V l * X * (V l).conjTranspose) = (Y * V l * X) * (V l).conjTranspose by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Existence of a Kraus form with at most |a||b| operators, from complete positivity. -/
theorem kraus_exists (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hcp : QAlgorithms.Entanglement.IsCompletelyPositive N) :
    ∃ V : Fin (Fintype.card a * Fintype.card b) → Matrix b a ℂ, ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose := by
  classical
  set m := Fintype.card a with hm
  set e : a ≃ Fin m := Fintype.equivFin a with he
  set Ω : Fin m × a → ℂ := fun p => if e p.2 = p.1 then 1 else 0 with hΩ
  have psd : (Matrix.vecMulVec Ω (star Ω)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star Ω
  set C := QAlgorithms.idTensorSuperop (R := Fin m) N (Matrix.vecMulVec Ω (star Ω)) with hC
  have Cpsd : C.PosSemidef := by
    have h := hcp m _ psd
    exact h
  have Cval : ∀ (i i' : a) (j j' : b), C (e i, j) (e i', j') = N (Matrix.single i i' 1) j j' := by
    intro i i' j j'
    show N (Matrix.of fun k k' => Matrix.vecMulVec Ω (star Ω) (e i, k) (e i', k')) j j' = _
    have : (Matrix.of fun k k' => Matrix.vecMulVec Ω (star Ω) (e i, k) (e i', k')) = Matrix.single i i' (1:ℂ) := by
      ext k k'
      rw [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      simp only [hΩ, e.injective.eq_iff]
      by_cases h1 : k = i <;> by_cases h2 : k' = i'
      · subst h1; subst h2; simp
      · rw [if_neg h2, star_zero, mul_zero, if_neg (fun h => h2 h.2.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
    rw [this]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m × b) (Fin m × b) ℂ, C = B.conjTranspose * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 Cpsd)
    exact ⟨B, by rw [hB, Matrix.star_eq_conjTranspose]⟩
  have card : Fintype.card (Fin m × b) = m * Fintype.card b := by
    rw [Fintype.card_prod, Fintype.card_fin]
  set f : Fin (m * Fintype.card b) ≃ Fin m × b := (Fintype.equivFinOfCardEq card).symm with hf
  set V : Fin (m * Fintype.card b) → Matrix b a ℂ := fun l => Matrix.of fun j i => star (B (f l) (e i, j)) with hV
  refine ⟨V, fun X => ?_⟩
  have onsingle : ∀ i i' : a, N (Matrix.single i i' (1:ℂ)) = ∑ l, V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose := by
    intro i i'
    ext j j'
    rw [← Cval, hB, Matrix.sum_apply, Matrix.mul_apply,
      ← f.sum_comp (fun k => B.conjTranspose (e i, j) k * B k (e i', j'))]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have : (V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose) j j' = V l j i * star (V l j' i') := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i']
      · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
      · intro k _ hk
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Eq.trans ?_ this.symm
    show star (B (f l) (e i, j)) * B (f l) (e i', j') = star (B (f l) (e i, j)) * star (star (B (f l) (e i', j')))
    rw [star_star]
  set R : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ :=
    { toFun := fun X => ∑ l, V l * X * (V l).conjTranspose
      map_add' := fun x y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] } with hR
  have eqR : N = R := by
    refine Matrix.ext_linearMap ℂ (fun i i' => ?_)
    refine LinearMap.ext_ring ?_
    exact onsingle i i'
  conv_lhs => rw [eqR]
  rfl

theorem sum_one {ι : Type} [Fintype ι] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) (tp : ∀ X : Matrix a a ℂ, (N X).trace = X.trace) [DecidableEq b] :
    ∑ l, (V l).conjTranspose * V l = 1 := by
  refine tr_pair _ _ (fun X => ?_)
  have h := tr_kraus V X 1
  simp only [Matrix.one_mul, Matrix.mul_one] at h
  rw [Matrix.one_mul, ← h, ← hV, tp]

end WCK
end

namespace WildeQIT.EntBreaking

/-- **Proposition 4.4.1**, Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
p. 158: "The adjoint `N† : L(ℋ_B) → L(ℋ_A)` of a quantum channel `N : L(ℋ_A) → L(ℋ_B)` is a
completely positive, unital map."

If `N` is a quantum channel and `Nadj` is its adjoint (Definition 4.4.6: the linear map with
`Tr{Y† N(X)} = Tr{N†(Y)† X}` for all `X`, `Y`), then `Nadj` is completely positive
(Definition 4.4.2) and unital, `Nadj(I_B) = I_A` (Definition 4.4.7, p. 157).

**Formalization Note.** The adjoint is unique, so quantifying over every linear `Nadj` satisfying
the defining equations (4.235) is a statement about `N†`. Complete positivity is
`QAlgorithms.Entanglement.IsCompletelyPositive` (reference as the first factor, every finite
size). -/
theorem _root_.solution {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (Nadj : Matrix b b ℂ →ₗ[ℂ] Matrix a a ℂ)
    (hN : IsQuantumChannel N) (hadj : IsAdjointMap N Nadj) :
    QAlgorithms.Entanglement.IsCompletelyPositive Nadj ∧ Nadj 1 = 1  := by
  obtain ⟨V, hV⟩ := WCK.kraus_exists N hN.1
  have adj : ∀ Y : Matrix b b ℂ, Nadj Y = ∑ l, (V l).conjTranspose * Y * ((V l).conjTranspose).conjTranspose := by
    intro Y
    simp only [Matrix.conjTranspose_conjTranspose]
    have key : (Nadj Y).conjTranspose = ∑ l, (V l).conjTranspose * Y.conjTranspose * V l := by
      refine WCK.tr_pair _ _ (fun X => ?_)
      rw [← hadj X Y, hV, WCK.tr_kraus]
    have h := congrArg Matrix.conjTranspose key
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at h
    rw [h]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨WCK.cp_of_kraus Nadj (fun l => (V l).conjTranspose) adj, ?_⟩
  rw [adj]
  simp only [Matrix.mul_one, Matrix.conjTranspose_conjTranspose]
  exact WCK.sum_one N V hV hN.2


end WildeQIT.EntBreaking

