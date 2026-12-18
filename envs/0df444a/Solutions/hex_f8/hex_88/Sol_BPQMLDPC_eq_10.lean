-- Prove2me | solution 1 for BPQMLDPC.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:07:52.175936+00:00
-- url     : https://prove2.me/submissions/596642d5-92c0-4923-87e9-001095244ebc

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

namespace Eq10Aux

/-! ### Roots of unity -/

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

/-- The additive character `j ↦ ω^{c j}`. -/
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

lemma rou_norm (q : ℕ) [NeZero q] (k : ZMod q) : ‖rou q k‖ = 1 := by
  rw [rou_eq, norm_pow, (prim q).norm'_eq_one (NeZero.ne q), one_pow]

lemma rou_neg_mul (q : ℕ) [NeZero q] (k : ZMod q) : rou q (-k) * rou q k = 1 := by
  rw [← rou_add, neg_add_cancel, rou_zero]

lemma conj_rou (q : ℕ) [NeZero q] (k : ZMod q) : (starRingEnd ℂ) (rou q k) = rou q (-k) := by
  have h1 : (starRingEnd ℂ) (rou q k) * rou q k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, rou_norm]; simp
  have h2 := rou_neg_mul q k
  have hne : rou q k ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma sqrtq_sq (q : ℕ) : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; simp

lemma q_ne (q : ℕ) [NeZero q] : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)

/-! ### Coordinates of the Fourier vectors, of `Γ_j` and of the canonical states -/

lemma sum_fourier_apply (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) :
    (∑ m : ZMod q, f m • fourierVec q m) a = ∑ m, f m * fourierFn q m a := by
  simp [fourierVec]

/-- The canonical PGM vector `|Γ_j⟩` is the computational basis vector `|j⟩`. -/
lemma gamma_apply (q : ℕ) [NeZero q] (j a : ZMod q) :
    (gammaVec q j) a = if a = j then 1 else 0 := by
  rw [gammaVec, sum_fourier_apply]
  have hterm : ∀ m : ZMod q, rou q (-(j * m)) / ((Real.sqrt q : ℝ) : ℂ) * fourierFn q m a =
      rou q ((a - j) * m) / q := by
    intro m
    rw [fourierFn, div_mul_div_comm, ← rou_add, sqrtq_sq]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_div, sum_rou]
  by_cases h : a = j
  · subst h; simp [q_ne q]
  · have : a - j ≠ 0 := sub_ne_zero.mpr h
    simp [this, h]

/-- Coordinates of the canonical states: `ψ_u(a) = (1/q) Σ_m √λ_m ω^{(a-u)m}`. -/
lemma canon_apply (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (u a : ZMod q) :
    (canonState lam u) a =
      (1 / (q : ℂ)) * ∑ m : ZMod q, ((Real.sqrt (lam m) : ℝ) : ℂ) * rou q ((a - u) * m) := by
  rw [canonState, sum_fourier_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [fourierFn]
  have hs := sqrtq_sq q
  have hsne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact q_ne q hs.symm
  have : rou q ((a - u) * m) = rou q (-(u * m)) * rou q (a * m) := by
    rw [← rou_add]; congr 1; ring
  rw [this, div_mul_div_comm, hs]
  ring

/-- `s(λ) = (1/q) Σ_m √λ_m`. -/
noncomputable def sval (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) : ℝ := (1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam m)

lemma canon_apply_self (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (u : ZMod q) :
    (canonState lam u) u = ((sval q lam : ℝ) : ℂ) := by
  rw [canon_apply, sval]
  simp [rou_zero]

/-! ### The canonical PGM `{Π_j ⊗ I}` -/

lemma pgmProj_apply (q : ℕ) [NeZero q] (j a b : ZMod q) :
    pgmProj q j a b = if a = j ∧ b = j then 1 else 0 := by
  simp only [pgmProj, pureDM, gamma_apply]
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]

lemma pgmHerald_eq (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (j : ZMod q) :
    pgmHerald q X j = Matrix.diagonal (fun p : ZMod q × X => if p.1 = j then (1 : ℂ) else 0) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [pgmHerald, Matrix.kroneckerMap_apply, pgmProj_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hxy : x = y <;>
    simp_all [eq_comm]

lemma pgmHerald_isPOVM (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] :
    IsPOVMq (pgmHerald q X) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [pgmHerald_eq, Matrix.posSemidef_diagonal_iff]
    intro p
    split_ifs <;> simp
  · ext ⟨a, x⟩ ⟨b, y⟩
    simp only [pgmHerald_eq, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : (a, x) = (b, y)
    · simp [h]
    · simp [h]

/-! ### Entries of the heralded mixture -/

lemma herald_apply {q : ℕ} {κ X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ψ : X → ZMod q → EuclideanSpace ℂ κ) (j : ZMod q) (a b : κ) (x y : X) :
    heraldOut p ψ j (a, x) (b, y) =
      if x = y then (p x : ℂ) * (ψ x j a * (starRingEnd ℂ) (ψ x j b)) else 0 := by
  simp only [heraldOut, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, pureDM, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx']
    · simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero (fun x' _ => ?_)
    by_cases h1 : x' = x
    · subst h1; simp [hxy]
    · simp [h1]

/-- The success probability of the canonical PGM on input `u`:
`Tr[(Π_u ⊗ I) W_H(u)] = Σ_x p_x s(λ_x)²`. -/
lemma pgm_trace (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (p : X → ℝ)
    (lam : X → ZMod q → ℝ) (u : ZMod q) :
    (pgmHerald q X u * canonHerald p lam u).trace =
      ∑ x, (p x : ℂ) * (((sval q (lam x)) ^ 2 : ℝ) : ℂ) := by
  rw [pgmHerald_eq, Matrix.trace]
  simp only [Matrix.diag, Matrix.diagonal_mul, Fintype.sum_prod_type, canonHerald, herald_apply,
    if_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h := canon_apply_self q (lam x) u
  simp only at h
  rw [h]
  rw [Complex.conj_ofReal]
  push_cast
  ring

/-! ### `Tr[N A] ≥ 0` for positive semidefinite `N`, `A` -/

lemma trace_mul_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] {N A : Matrix ι ι ℂ}
    (hN : N.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (N * A).trace.re := by
  have hs := hN.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  rw [hs]
  set U := hN.1.eigenvectorUnitary
  set D := Matrix.diagonal (RCLike.ofReal ∘ hN.1.eigenvalues : ι → ℂ)
  have h1 : ((U : Matrix ι ι ℂ) * D * (star U : Matrix ι ι ℂ) * A).trace =
      (D * ((star U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ))).trace := by
    rw [show (U : Matrix ι ι ℂ) * D * (star U : Matrix ι ι ℂ) * A =
      (U : Matrix ι ι ℂ) * (D * ((star U : Matrix ι ι ℂ) * A)) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have hB : ((star U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [Matrix.trace]
  simp only [Matrix.diag, D, Matrix.diagonal_mul, Function.comp, Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h2 := hB.diag_nonneg (i := i)
  have h3 := hN.eigenvalues_nonneg i
  have h4 : (RCLike.ofReal (hN.1.eigenvalues i) : ℂ) = ((hN.1.eigenvalues i : ℝ) : ℂ) := rfl
  rw [h4, Complex.re_ofReal_mul]
  exact mul_nonneg h3 ((Complex.nonneg_iff.mp h2).1)

/-! ### Rank-one quadratic forms -/

lemma qf_vmv {ι : Type*} [Fintype ι] (φ v : ι → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec φ (star φ) *ᵥ v) = ((‖star φ ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have hB : (∑ a, star (v a) * φ a) = star (∑ b, star (φ b) * v b) := by
    rw [star_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [star_mul', star_star, mul_comm]
  have : star v ⬝ᵥ (Matrix.vecMulVec φ (star φ) *ᵥ v) =
      (∑ a, star (v a) * φ a) * (∑ b, star (φ b) * v b) := by
    rw [Finset.sum_mul_sum]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  rw [this, hB]
  have h := Complex.conj_mul' (∑ b, star (φ b) * v b)
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.ofReal_pow, ← h]
  rfl

lemma pureDM_eq {κ : Type} (ψ : EuclideanSpace ℂ κ) :
    pureDM ψ = Matrix.vecMulVec (⇑ψ) (star (⇑ψ)) := by
  ext a b
  rfl

/-! ### Block-diagonal (heralded) matrices -/

/-- `Σ_x p_x M_x ⊗ |x⟩⟨x|`. -/
noncomputable def blockSum {κ X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (M : X → Matrix κ κ ℂ) : Matrix (κ × X) (κ × X) ℂ :=
  ∑ x : X, ((p x : ℝ) : ℂ) • (M x ⊗ₖ Matrix.single x x (1 : ℂ))

lemma blockSum_apply {κ X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (M : X → Matrix κ κ ℂ) (a b : κ) (x y : X) :
    blockSum p M (a, x) (b, y) = if x = y then (p x : ℂ) * M x a b else 0 := by
  simp only [blockSum, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx']
    · simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero (fun x' _ => ?_)
    by_cases h1 : x' = x
    · subst h1; simp [hxy]
    · simp [h1]

lemma blockSum_psd {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (M : X → Matrix κ κ ℂ) (hM : ∀ x, (M x).PosSemidef) :
    (blockSum p M).PosSemidef := by
  refine Matrix.posSemidef_sum _ (fun x _ => ?_)
  have hs : (Matrix.single x x (1 : ℂ)).PosSemidef := by
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal (fun y => ?_)
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  exact ((hM x).kronecker hs).smul (Complex.zero_le_real.mpr (hp x))

lemma blockSum_trace {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X] (p : X → ℝ)
    (M : X → Matrix κ κ ℂ) : (blockSum p M).trace = ∑ x, (p x : ℂ) * (M x).trace := by
  simp only [blockSum, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
    Matrix.trace_single_eq_same, mul_one, smul_eq_mul]

lemma canonHerald_eq {q : ℕ} [NeZero q] {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (lam : X → ZMod q → ℝ) (u : ZMod q) :
    canonHerald p lam u = blockSum p (fun x => pureDM (canonState (lam x) u)) := rfl

/-! ### The dual certificate -/

/-- `Y_λ = (s(λ)/q) Σ_m √λ_m |v_m⟩⟨v_m|`. -/
noncomputable def Ycomp (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) : Matrix (ZMod q) (ZMod q) ℂ :=
  ((sval q lamx / q : ℝ) : ℂ) • ∑ m : ZMod q, ((Real.sqrt (lamx m) : ℝ) : ℂ) •
    Matrix.vecMulVec (fourierFn q m) (star (fourierFn q m))

lemma fourier_normsq (q : ℕ) [NeZero q] (m a : ZMod q) :
    fourierFn q m a * star (fourierFn q m a) = 1 / (q : ℂ) := by
  have hs := sqrtq_sq q
  rw [fourierFn, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hs,
    conj_rou, mul_comm (rou q (a * m)), rou_neg_mul]

lemma Ycomp_trace (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) :
    (Ycomp q lamx).trace = (((sval q lamx) ^ 2 : ℝ) : ℂ) := by
  simp only [Ycomp, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_vecMulVec, dotProduct,
    Pi.star_apply, fourier_normsq, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq := q_ne q
  rw [mul_one_div_cancel hq]
  simp only [mul_one]
  rw [sval]
  push_cast
  field_simp

lemma sval_nonneg (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) : 0 ≤ sval q lamx := by
  unfold sval
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun m _ => Real.sqrt_nonneg _))

lemma Ycomp_psd (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) : (Ycomp q lamx).PosSemidef := by
  unfold Ycomp
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ (fun m _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (Real.sqrt_nonneg _)))) ?_
  exact Complex.zero_le_real.mpr (div_nonneg (sval_nonneg q lamx) (Nat.cast_nonneg q))

lemma Ycomp_qf (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) (v : ZMod q → ℂ) :
    star v ⬝ᵥ (Ycomp q lamx *ᵥ v) =
      ((sval q lamx / q * ∑ m : ZMod q, Real.sqrt (lamx m) * ‖star (fourierFn q m) ⬝ᵥ v‖ ^ 2 : ℝ)
        : ℂ) := by
  unfold Ycomp
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, qf_vmv, smul_eq_mul]
  push_cast
  ring

/-- The canonical state as a combination of Fourier vectors. -/
lemma canon_fun (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) (u : ZMod q) :
    (⇑(canonState lamx u) : ZMod q → ℂ) =
      ∑ m : ZMod q, (((Real.sqrt (lamx m) : ℝ) : ℂ) * rou q (-(u * m)) / ((Real.sqrt q : ℝ) : ℂ)) •
        fourierFn q m := by
  funext a
  rw [canonState, sum_fourier_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

lemma coef_norm (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) (u m : ZMod q) :
    ‖((Real.sqrt (lamx m) : ℝ) : ℂ) * rou q (-(u * m)) / ((Real.sqrt q : ℝ) : ℂ)‖ =
      Real.sqrt (lamx m) / Real.sqrt q := by
  rw [norm_div, norm_mul, rou_norm, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The component inequality `s(λ)/q · Σ_m √λ_m |v_m⟩⟨v_m| ≥ (1/q) |ψ_u⟩⟨ψ_u|`. -/
lemma comp_psd (q : ℕ) [NeZero q] (lamx : ZMod q → ℝ) (u : ZMod q) :
    (Ycomp q lamx - ((1 / q : ℝ) : ℂ) • pureDM (canonState lamx u)).PosSemidef := by
  set ψf : ZMod q → ℂ := ⇑(canonState lamx u) with hψf
  rw [pureDM_eq]
  have hR : (((1 / q : ℝ) : ℂ) • Matrix.vecMulVec ψf (star ψf)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by positivity))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((Ycomp_psd q lamx).1.sub hR.1)
    (fun v => ?_)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, qf_vmv, Ycomp_qf,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
  -- the Cauchy–Schwarz estimate
  set β : ZMod q → ℂ := fun m => star (fourierFn q m) ⬝ᵥ v with hβ
  set α : ZMod q → ℂ := fun m =>
    ((Real.sqrt (lamx m) : ℝ) : ℂ) * rou q (-(u * m)) / ((Real.sqrt q : ℝ) : ℂ) with hα
  have hB : star ψf ⬝ᵥ v = ∑ m, star (α m) * β m := by
    rw [hψf, canon_fun, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [star_smul, smul_dotProduct, smul_eq_mul]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hqpos)
  have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  set T : ℝ := ∑ m, Real.sqrt (lamx m) / Real.sqrt q * ‖β m‖ with hT
  have h1 : ‖star ψf ⬝ᵥ v‖ ≤ T := by
    rw [hB, hT]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun m _ => ?_)))
    rw [norm_mul, norm_star, hα]
    simp only
    rw [coef_norm]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun m _ =>
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))
  have h2 : T ^ 2 ≤ sval q lamx * ∑ m, Real.sqrt (lamx m) * ‖β m‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m => Real.sqrt (Real.sqrt (lamx m)) / Real.sqrt q)
      (fun m => Real.sqrt (Real.sqrt (lamx m)) * ‖β m‖)
    have hfg : ∀ m, Real.sqrt (Real.sqrt (lamx m)) / Real.sqrt q *
        (Real.sqrt (Real.sqrt (lamx m)) * ‖β m‖) = Real.sqrt (lamx m) / Real.sqrt q * ‖β m‖ := by
      intro m
      have := Real.mul_self_sqrt (Real.sqrt_nonneg (lamx m))
      rw [div_mul_eq_mul_div, ← mul_assoc, this, div_mul_eq_mul_div]
    have hf2 : ∀ m, (Real.sqrt (Real.sqrt (lamx m)) / Real.sqrt q) ^ 2 = Real.sqrt (lamx m) / q := by
      intro m
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt hqpos)]
    have hg2 : ∀ m, (Real.sqrt (Real.sqrt (lamx m)) * ‖β m‖) ^ 2 =
        Real.sqrt (lamx m) * ‖β m‖ ^ 2 := by
      intro m
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    simp only [hfg, hf2, hg2] at hcs
    have hsv : ∑ m : ZMod q, Real.sqrt (lamx m) / q = sval q lamx := by
      rw [sval, ← Finset.sum_div, one_div_mul_eq_div]
    rw [hsv] at hcs
    exact hcs
  have h3 : ‖star ψf ⬝ᵥ v‖ ^ 2 ≤ sval q lamx * ∑ m, Real.sqrt (lamx m) * ‖β m‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h4 : sval q lamx / q * ∑ m, Real.sqrt (lamx m) * ‖β m‖ ^ 2 - 1 / q * ‖star ψf ⬝ᵥ v‖ ^ 2 =
      (1 / q) * (sval q lamx * ∑ m, Real.sqrt (lamx m) * ‖β m‖ ^ 2 - ‖star ψf ⬝ᵥ v‖ ^ 2) := by
    ring
  rw [h4]
  exact mul_nonneg (by positivity) (by linarith)

/-! ### Optimality of the canonical PGM -/

/-- The value `Σ_x p_x s(λ_x)²`. -/
noncomputable def Sval {q : ℕ} [NeZero q] {X : Type} [Fintype X] (p : X → ℝ)
    (lam : X → ZMod q → ℝ) : ℝ :=
  ∑ x, p x * (sval q (lam x)) ^ 2

lemma pgm_trace_re (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (p : X → ℝ)
    (lam : X → ZMod q → ℝ) (u : ZMod q) :
    (pgmHerald q X u * canonHerald p lam u).trace.re = Sval p lam := by
  rw [pgm_trace, Complex.re_sum, Sval]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.re_ofReal_mul, Complex.ofReal_re]

lemma succ_le (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsProbVec p) (lam : X → ZMod q → ℝ) (N : ZMod q → Matrix (ZMod q × X) (ZMod q × X) ℂ)
    (hN : IsPOVMq N) : succProb N (canonHerald p lam) ≤ Sval p lam := by
  set Y := blockSum p (fun x => Ycomp q (lam x)) with hYdef
  have hY : ∀ u, (Y - ((1 / q : ℝ) : ℂ) • canonHerald p lam u).PosSemidef := by
    intro u
    have heq : Y - ((1 / q : ℝ) : ℂ) • canonHerald p lam u =
        blockSum p (fun x => Ycomp q (lam x) - ((1 / q : ℝ) : ℂ) •
          pureDM (canonState (lam x) u)) := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [canonHerald_eq, hYdef, Matrix.sub_apply, Matrix.smul_apply, blockSum_apply,
        blockSum_apply, blockSum_apply]
      by_cases hxy : x = y
      · simp only [hxy, if_true, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp [hxy]
    rw [heq]
    exact blockSum_psd p hp.1 _ (fun x => comp_psd q (lam x) u)
  have key : ∀ u, (1 / q : ℝ) * (N u * canonHerald p lam u).trace.re ≤ (N u * Y).trace.re := by
    intro u
    have h := trace_mul_nonneg' (hN.1 u) (hY u)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul] at h
    linarith
  have hYtr : Y.trace.re = Sval p lam := by
    rw [hYdef, blockSum_trace, Complex.re_sum, Sval]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Ycomp_trace, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc succProb N (canonHerald p lam)
      = ∑ u, (1 / q : ℝ) * (N u * canonHerald p lam u).trace.re := by
        rw [succProb, Finset.mul_sum]
    _ ≤ ∑ u, (N u * Y).trace.re := Finset.sum_le_sum (fun u _ => key u)
    _ = ((∑ u, N u) * Y).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    _ = Sval p lam := by rw [hN.2, Matrix.one_mul, hYtr]

lemma optSucc_eq (q : ℕ) [NeZero q] (X : Type) [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : IsProbVec p) (lam : X → ZMod q → ℝ) :
    optSucc (canonHerald p lam) = Sval p lam := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨pgmHerald q X, pgmHerald_isPOVM q X⟩, ?_⟩, ?_⟩
  · show succProb (pgmHerald q X) (canonHerald p lam) = Sval p lam
    rw [succProb]
    simp only [pgm_trace_re, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp
  · rintro _ ⟨N, rfl⟩
    exact succ_le q X p hp lam N.1 N.2

end Eq10Aux

open Eq10Aux

/-- arXiv:2609.05857v2, Eq. (10), p. 13: for a heralded mixture `W_H` in canonical form with
component eigen lists `λ_x`, the PGM `{Π_j ⊗ I}` has the same conditional error probability for
every input symbol `j`:
`1 − Tr[(Π_j ⊗ I) W_H(j)] = Σ_x p_x (1 − ((1/q) Σ_m √λ_{x,m})²) = Perr(W_H)`. -/
theorem solution {q : ℕ} [NeZero q] (_hq : q.Prime) {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (lam : X → ZMod q → ℝ) (hp : IsProbVec p) (_hlam : ∀ x, IsEigenListVec (lam x))
    (j : ZMod q) :
    1 - (pgmHerald q X j * canonHerald p lam j).trace.re =
        ∑ x, p x * (1 - ((1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam x m)) ^ 2) ∧
      1 - (pgmHerald q X j * canonHerald p lam j).trace.re = optErr (canonHerald p lam) := by
  rw [pgm_trace_re]
  refine ⟨?_, ?_⟩
  · have h1 : ∑ x, p x * (1 - ((1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam x m)) ^ 2) =
        ∑ x, p x - Sval p lam := by
      rw [Sval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [sval]
      ring
    rw [h1, hp.2]
  · rw [optErr, optSucc_eq q X p hp lam]
