-- Prove2me | solution 1 for WildeQIT.EntBreaking.entanglementBreaking_iff_unitRank_kraus
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:13:26.58514+00:00
-- url     : https://prove2.me/submissions/afb9e9fd-e9c9-4444-bf5f-438cd6397cbd

import Definitions.hex_dc.hex_7f.Def_WildeQIT_EntBreaking_IsChoiKrausDecomposition
import Definitions.hex_bb.hex_67.Def_WildeQIT_EntBreaking_IsEntanglementBreaking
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

/-- An entanglement-breaking channel is measure-and-prepare, from the separability of its Choi state. -/
theorem eb_form {b : Type} [Fintype b] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (tp : ∀ X : Matrix a a ℂ, (N X).trace = X.trace)
    (hcp : QAlgorithms.Entanglement.IsCompletelyPositive N)
    (hEB : WildeQIT.EntBreaking.IsEntanglementBreaking N) [Nonempty a] :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → a → ℂ) (φ : ι → b → ℂ),
      (∀ x, 0 ≤ w x) ∧ (∀ x, ∑ i, ‖u x i‖ ^ 2 = 1) ∧ (∀ x, ∑ j, ‖φ x j‖ ^ 2 = 1) ∧
      ∀ i i' : a, N (Matrix.single i i' (1:ℂ)) = ∑ x, ((w x : ℂ) * (u x i * star (u x i'))) • Matrix.vecMulVec (φ x) (star (φ x)) := by
  classical
  set m := Fintype.card a with hm
  have m0 : 0 < m := Fintype.card_pos
  have mC : (m:ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  set e : a ≃ Fin m := Fintype.equivFin a with he
  set Ω : Fin m × a → ℂ := fun p => if e p.2 = p.1 then 1 else 0 with hΩ
  set ρ : Matrix (Fin m × a) (Fin m × a) ℂ := ((m:ℝ)⁻¹ : ℝ) • Matrix.vecMulVec Ω (star Ω) with hρ
  have psd : ρ.PosSemidef := by
    have h := (Matrix.posSemidef_vecMulVec_self_star Ω).smul (show (0:ℂ) ≤ (((m:ℝ)⁻¹ : ℝ) : ℂ) by
      exact_mod_cast inv_nonneg.2 (Nat.cast_nonneg m))
    exact h
  have trρ : ρ.trace = 1 := by
    have : Matrix.trace (Matrix.vecMulVec Ω (star Ω)) = (m:ℂ) := by
      rw [Matrix.trace_vecMulVec]
      unfold dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have : ∀ y : a, ∑ k : Fin m, Ω (k, y) * star Ω (k, y) = 1 := by
        intro y
        rw [Finset.sum_eq_single (e y)]
        · simp [hΩ]
        · intro k _ hk
          simp [hΩ, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hρ, Matrix.trace_smul, this, Complex.real_smul]
    push_cast
    rw [inv_mul_cancel₀ mC]
  obtain ⟨ι, fι, p, ψ, φ, p0, _, ψn, φn, hs⟩ := hEB m ρ ⟨psd, trρ⟩
  have val : ∀ (i i' : a) (j j' : b), QAlgorithms.idTensorSuperop (R := Fin m) N ρ (e i, j) (e i', j')
      = (((m:ℝ)⁻¹ : ℝ) : ℂ) * N (Matrix.single i i' (1:ℂ)) j j' := by
    intro i i' j j'
    show N (Matrix.of fun k k' => ρ (e i, k) (e i', k')) j j' = _
    have : (Matrix.of fun k k' => ρ (e i, k) (e i', k')) = (((m:ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single i i' (1:ℂ) := by
      ext k k'
      rw [Matrix.of_apply, Matrix.smul_apply, hρ, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      congr 1
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      simp only [hΩ, e.injective.eq_iff]
      by_cases h1 : k = i <;> by_cases h2 : k' = i'
      · subst h1; subst h2; simp
      · rw [if_neg h2, star_zero, mul_zero, if_neg (fun h => h2 h.2.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
    rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨ι, fι, fun x => (m:ℝ) * p x, fun x i => ψ x (e i), φ, fun x => mul_nonneg (Nat.cast_nonneg _) (p0 x), ?_, φn, ?_⟩
  · intro x
    rw [← ψn x]
    exact e.sum_comp (fun k => ‖ψ x k‖ ^ 2)
  intro i i'
  ext j j'
  have h := val i i' j j'
  rw [hs] at h
  have mi : (((m:ℝ)⁻¹ : ℝ) : ℂ) = (m:ℂ)⁻¹ := by push_cast; rfl
  rw [mi, eq_inv_mul_iff_mul_eq₀ mC] at h
  rw [← h, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  push_cast; ring

end WCK
end

namespace WildeQIT.EntBreaking

/-- **Theorem 4.6.1**, Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
p. 167: "A channel is entanglement-breaking if and only if it has a Kraus representation with
Kraus operators that are unit rank."

Let `N : L(ℋ_A) → L(ℋ_B)` be a quantum channel. Then `id_R ⊗ N` sends every state of `RA` to a
separable state of `RB`, for references `R` of every finite size (Definition 4.6.8), if and only if
`N` has a Choi–Kraus decomposition `N(X) = ∑_l V_l X V_l†`, `∑_l V_l† V_l = I_A`, in which every
Kraus operator `V_l` has rank exactly one.

**Formalization Note.** "Unit rank" is `Matrix.rank (V l) = 1`, so a zero operator does not
count as unit rank. The Kraus index set is `Fin d` for some `d`. -/
theorem _root_.solution {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hN : IsQuantumChannel N) :
    IsEntanglementBreaking N ↔
      ∃ (d : ℕ) (V : Fin d → Matrix b a ℂ),
        IsChoiKrausDecomposition N V ∧ ∀ l, (V l).rank = 1  := by
  classical
  constructor
  · intro hEB
    rcases isEmpty_or_nonempty a with ha | ha
    · refine ⟨0, fun i => i.elim0, ⟨fun X => ?_, ?_⟩, fun i => i.elim0⟩
      · have : X = 0 := Subsingleton.elim _ _
        rw [this, map_zero]
        simp
      · exact Subsingleton.elim _ _
    obtain ⟨ι, fι, w, u, φ, w0, un, φn, hD⟩ := WCK.eb_form N hN.2 hN.1 hEB
    set S := {x : ι // w x ≠ 0} with hS
    set f := Fintype.equivFin S with hf
    set V : Fin (Fintype.card S) → Matrix b a ℂ := fun l =>
      ((Real.sqrt (w (f.symm l).1) : ℝ) : ℂ) • Matrix.vecMulVec (φ (f.symm l).1) (u (f.symm l).1) with hV
    have kr : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose := by
      have onsingle : ∀ i i' : a, N (Matrix.single i i' (1:ℂ)) = ∑ l, V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose := by
        intro i i'
        rw [hD]
        set T : ι → Matrix b b ℂ := fun x => ((w x : ℂ) * (u x i * star (u x i'))) • Matrix.vecMulVec (φ x) (star (φ x)) with hT
        have drop : ∑ x, T x = ∑ y : S, T y.1 := by
          rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun x => w x ≠ 0) (f := T) (fun x _ h e => h (by simp [hT, e]))]
          exact Finset.sum_subtype _ (fun x => by simp) T
        rw [drop, ← f.symm.sum_comp (fun y => T y.1)]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        set x := (f.symm l).1 with hx
        ext j j'
        have rhs : (V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose) j j' = V l j i * star (V l j' i') := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i']
          · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
          · intro k _ hk
            rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [rhs]
        have sq : ((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ) = (w x : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (w0 x)]
        show ((w x : ℂ) * (u x i * star (u x i'))) * (φ x j * star (φ x j'))
          = (((Real.sqrt (w x) : ℝ) : ℂ) * (φ x j * u x i)) * star (((Real.sqrt (w x) : ℝ) : ℂ) * (φ x j' * u x i'))
        have st : star ((Real.sqrt (w x) : ℝ) : ℂ) = ((Real.sqrt (w x) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [star_mul', star_mul', st, ← sq]
        ring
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
      intro X
      conv_lhs => rw [eqR]
      rfl
    refine ⟨_, V, ⟨kr, WCK.sum_one N V kr hN.2⟩, fun l => ?_⟩
    set x := (f.symm l).1 with hx
    have c0 : ((Real.sqrt (w x) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < w x := lt_of_le_of_ne (w0 x) (Ne.symm (f.symm l).2)
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    have nz : ∀ {κ : Type} [Fintype κ] (v : κ → ℂ), ∑ j, ‖v j‖ ^ 2 = 1 → ∃ j, v j ≠ 0 := by
      intro κ _ v hv
      by_contra h
      push Not at h
      simp [h] at hv
    obtain ⟨j, hj⟩ := nz (φ x) (φn x)
    obtain ⟨i, hi⟩ := nz (u x) (un x)
    have le : (V l).rank ≤ 1 := by
      have e : V l = Matrix.vecMulVec (((Real.sqrt (w x) : ℝ) : ℂ) • φ x) (u x) := by
        rw [Matrix.smul_vecMulVec]
      rw [e]; exact Matrix.rank_vecMulVec_le _ _
    have ne : (V l).rank ≠ 0 := by
      intro h
      have z : V l = 0 := by
        rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
        refine Matrix.toLin'.injective ?_
        rw [map_zero, Matrix.toLin'_apply']
        exact h
      have := congrFun (congrFun z j) i
      exact (mul_ne_zero c0 (mul_ne_zero hj hi)) this
    omega
  · rintro ⟨d, V, ⟨kr, one⟩, rk⟩ r ρ hρ
    open scoped ComplexOrder in
    -- each rank-one Kraus operator factorises
    have fac : ∀ l, ∃ (v : b → ℂ) (z : a → ℂ), V l = Matrix.vecMulVec v z ∧ ∑ j, ‖v j‖ ^ 2 = 1 := by
      intro l
      have r1 := rk l
      rw [Matrix.rank] at r1
      obtain ⟨g, g0, hg⟩ := finrank_eq_one_iff'.1 r1
      have gne : (g.1 : b → ℂ) ≠ 0 := fun h => g0 (Subtype.ext h)
      have col : ∀ i, ∃ c : ℂ, c • (g.1 : b → ℂ) = fun j => V l j i := by
        intro i
        have mem : (fun j => V l j i) ∈ LinearMap.range (V l).mulVecLin := by
          refine ⟨Pi.single i 1, ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
          rfl
        obtain ⟨c, hc⟩ := hg ⟨_, mem⟩
        exact ⟨c, congrArg Subtype.val hc⟩
      choose c hc using col
      set s : ℝ := ∑ j, ‖(g.1 : b → ℂ) j‖ ^ 2 with hs
      have s0 : 0 < s := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 gne
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        exact pow_pos (norm_pos_iff.2 hj) 2
      have sq0 : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 s0).ne'
      refine ⟨((Real.sqrt s : ℝ) : ℂ)⁻¹ • (g.1 : b → ℂ), fun i => ((Real.sqrt s : ℝ) : ℂ) * c i, ?_, ?_⟩
      · ext j i
        rw [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        have h := congrFun (hc i) j
        rw [Pi.smul_apply, smul_eq_mul] at h
        rw [← h]
        field_simp
      · have : ∀ j, ‖(((Real.sqrt s : ℝ) : ℂ)⁻¹ • (g.1 : b → ℂ)) j‖ ^ 2 = s⁻¹ * ‖(g.1 : b → ℂ) j‖ ^ 2 := by
          intro j
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, inv_pow, Real.sq_sqrt s0.le]
        rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, ← hs, inv_mul_cancel₀ s0.ne']
    choose v z hvz vn using fac
    set W : Fin d → Matrix (Fin r) (Fin r × a) ℂ := fun l => Matrix.of fun s q => if s = q.1 then z l q.2 else 0 with hW
    set σ : Fin d → Matrix (Fin r) (Fin r) ℂ := fun l => W l * ρ * (W l).conjTranspose with hσ
    have σpsd : ∀ l, ∃ B : Matrix (Fin r) (Fin r) ℂ, σ l = B.conjTranspose * B := by
      intro l
      open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
      have h : (σ l).PosSemidef := hρ.1.mul_mul_conjTranspose_same (W l)
      open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 h)
      exact ⟨B, by rw [hB, Matrix.star_eq_conjTranspose]⟩
    choose B hB using σpsd
    set rows : Fin d × Fin r → Fin r → ℂ := fun x s => star (B x.1 x.2 s) with hrows
    have dec : ∀ l, σ l = ∑ k, Matrix.vecMulVec (rows (l, k)) (star (rows (l, k))) := by
      intro l
      ext s t
      rw [hB, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply]
      simp only [hrows, star_star]
    have big : QAlgorithms.idTensorSuperop (R := Fin r) N ρ
        = ∑ x : Fin d × Fin r, Matrix.kronecker (Matrix.vecMulVec (rows x) (star (rows x))) (Matrix.vecMulVec (v x.1) (star (v x.1))) := by
      rw [WCK.idT_kraus N V kr]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have e : (Matrix.of fun (p : Fin r × b) (q : Fin r × a) => if p.1 = q.1 then V l p.2 q.2 else 0)
          = (Matrix.of fun (p : Fin r × b) (s : Fin r) => if p.1 = s then v l p.2 else 0) * W l := by
        ext ⟨t, j⟩ ⟨s, i⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single t]
        · simp only [Matrix.of_apply, hW, if_true]
          split_ifs
          · rw [hvz]; rfl
          · rw [mul_zero]
        · intro k _ hk
          simp only [Matrix.of_apply, if_neg (Ne.symm hk), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      set E : Matrix (Fin r × b) (Fin r) ℂ := Matrix.of fun p s => if p.1 = s then v l p.2 else 0 with hE
      have e2 : E * W l * ρ * (E * W l).conjTranspose = E * σ l * E.conjTranspose := by
        rw [hσ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [e, e2]
      ext ⟨s, j⟩ ⟨t, j'⟩
      have lhs : (E * σ l * E.conjTranspose) (s, j) (t, j') = σ l s t * (v l j * star (v l j')) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single t]
        · rw [Matrix.mul_apply, Finset.sum_eq_single s]
          · simp only [hE, Matrix.conjTranspose_apply, Matrix.of_apply, if_true]; ring
          · intro k _ hk
            simp only [hE, Matrix.of_apply, if_neg (Ne.symm hk), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          simp only [hE, Matrix.conjTranspose_apply, Matrix.of_apply, if_neg (Ne.symm hk), star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [lhs, Matrix.sum_apply, dec l, Matrix.sum_apply, Finset.sum_mul]
      rfl
    set nsq : Fin d × Fin r → ℝ := fun x => ∑ s, ‖rows x s‖ ^ 2 with hnsq
    have n0 : ∀ x, 0 ≤ nsq x := fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have unitTr : ∀ {κ : Type} [Fintype κ] (y : κ → ℂ), (Matrix.vecMulVec y (star y)).trace = ((∑ j, ‖y j‖ ^ 2 : ℝ) : ℂ) := by
      intro κ _ y
      rw [Matrix.trace_vecMulVec]
      unfold dotProduct
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    have total : ∑ x, nsq x = 1 := by
      have tr1 : (QAlgorithms.idTensorSuperop (R := Fin r) N ρ).trace = 1 := by
        have : (QAlgorithms.idTensorSuperop (R := Fin r) N ρ).trace = ρ.trace := by
          unfold Matrix.trace Matrix.diag
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          exact hN.2 (Matrix.of fun i i' => ρ (s, i) (s, i'))
        rw [this, hρ.2]
      rw [big, Matrix.trace_sum] at tr1
      have each : ∀ x : Fin d × Fin r, (Matrix.kronecker (Matrix.vecMulVec (rows x) (star (rows x))) (Matrix.vecMulVec (v x.1) (star (v x.1)))).trace
          = ((nsq x : ℝ) : ℂ) := by
        intro x
        refine (Matrix.trace_kronecker _ _).trans ?_
        rw [unitTr, unitTr, vn, Complex.ofReal_one, mul_one]
      rw [Finset.sum_congr rfl (fun x _ => each x), ← Complex.ofReal_sum] at tr1
      exact_mod_cast tr1
    -- a default unit vector for the zero rows
    have ner : Nonempty (Fin r) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := total
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    obtain ⟨s0⟩ := ner
    set unit : Fin d × Fin r → Fin r → ℂ := fun x => if nsq x = 0 then Pi.single s0 1 else ((Real.sqrt (nsq x) : ℝ) : ℂ)⁻¹ • rows x with hunit
    have un : ∀ x, ∑ s, ‖unit x s‖ ^ 2 = 1 := by
      intro x
      by_cases h : nsq x = 0
      · simp only [hunit, if_pos h]
        rw [Finset.sum_eq_single s0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have pos : 0 < nsq x := lt_of_le_of_ne (n0 x) (Ne.symm h)
      have : ∀ s, ‖unit x s‖ ^ 2 = (nsq x)⁻¹ * ‖rows x s‖ ^ 2 := by
        intro s
        simp only [hunit, if_neg h]
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt pos.le]
      rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.mul_sum]
      exact inv_mul_cancel₀ h
    have scale : ∀ x, ((nsq x : ℝ) : ℂ) • Matrix.vecMulVec (unit x) (star (unit x)) = Matrix.vecMulVec (rows x) (star (rows x)) := by
      intro x
      by_cases h : nsq x = 0
      · have z : rows x = 0 := by
          funext s
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h s (Finset.mem_univ _)
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        rw [h, Complex.ofReal_zero, zero_smul, z, Matrix.zero_vecMulVec]
      have pos : 0 < nsq x := lt_of_le_of_ne (n0 x) (Ne.symm h)
      ext s t
      simp only [hunit, if_neg h, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
      have c0 : ((Real.sqrt (nsq x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 pos).ne'
      have sq : ((nsq x : ℝ) : ℂ) = ((Real.sqrt (nsq x) : ℝ) : ℂ) * ((Real.sqrt (nsq x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt pos.le]
      have st : star (((Real.sqrt (nsq x) : ℝ) : ℂ)⁻¹ * rows x t) = ((Real.sqrt (nsq x) : ℝ) : ℂ)⁻¹ * star (rows x t) := by
        rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [st, sq]
      field_simp
    refine ⟨Fin d × Fin r, inferInstance, nsq, unit, fun x => v x.1, n0, total, un, fun x => vn x.1, ?_⟩
    rw [big]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← scale x]
    exact Matrix.smul_kronecker _ _ _


end WildeQIT.EntBreaking

