-- Prove2me | solution 1 for MFInterchange.proposition_B_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:03:09.110115+00:00
-- url     : https://prove2.me/submissions/f97d034b-94e8-44f3-a6ab-7a8256167b59

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_44.hex_89.Thm_MFInterchange_lemma_B_3
import Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
import Theorems.hex_1b.hex_73.Thm_MFInterchange_lemma_2_9

/- Excerpted from PaperLib.LinearAlgebra.Matrix.GellMann at
94fff692b0dbcb180cc59e69209efff65358e7d3, Apache-2.0. The general
generator, trace expansion and completeness results are included below. -/


open scoped ComplexConjugate Matrix

namespace Matrix

/-! ### 1. $\mathfrak{su}(N)$ Generator Families -/

section SUNGeneratorFamily

/-- A family `T : ι → Matrix m m ℂ` is an **`𝔰𝔲(N)` generator family** if
`Fintype.card ι + 1 = Fintype.card m ^ 2`, each `T a` is Hermitian and traceless,
`(T a * T a).trace = 2` for all `a`, and `(T a * T b).trace = 0` whenever `a ≠ b`. -/
def IsSUNGeneratorFamily {m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ) : Prop :=
  Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
    (∀ a, (T a).IsHermitian) ∧
    (∀ a, (T a).trace = 0) ∧
    (∀ a, (T a * T a).trace = 2) ∧
    (∀ a b, a ≠ b → (T a * T b).trace = 0)

/-- Definitional equality for `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_def {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T =
      (Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0)) := by
  rfl

/-- Characterization of `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T ↔
      Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0) := by
  rfl

namespace IsSUNGeneratorFamily

variable {m ι : Type*} [Fintype m] [Fintype ι] {T : ι → Matrix m m ℂ}

/-- Cardinality relation `|ι| + 1 = |m| ^ 2` for an `𝔰𝔲(N)` generator family. -/
theorem card_add_one (hT : IsSUNGeneratorFamily T) :
    Fintype.card ι + 1 = Fintype.card m ^ 2 := by
  exact hT.1

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is Hermitian. -/
theorem isHermitian (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).IsHermitian := by
  exact hT.2.1 a

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is traceless. -/
@[simp]
theorem trace_eq_zero (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).trace = 0 := by
  exact hT.2.2.1 a

/-- Self-product trace normalization `(T a * T a).trace = 2`. -/
@[simp]
theorem trace_mul_self (hT : IsSUNGeneratorFamily T) (a : ι) : (T a * T a).trace = 2 := by
  exact hT.2.2.2.1 a

/-- Orthogonality `(T a * T b).trace = 0` for distinct indices `a ≠ b`. -/
theorem trace_mul_of_ne (hT : IsSUNGeneratorFamily T) {a b : ι} (hab : a ≠ b) :
    (T a * T b).trace = 0 := by
  exact hT.2.2.2.2 a b hab

/-- Unified orthogonality formula `(T a * T b).trace = if a = b then 2 else 0`. -/
theorem trace_mul_eq_ite [DecidableEq ι] (hT : IsSUNGeneratorFamily T) (a b : ι) :
    (T a * T b).trace = if a = b then 2 else 0 := by
  split_ifs with h
  · subst h
    exact hT.trace_mul_self a
  · exact hT.trace_mul_of_ne h

end IsSUNGeneratorFamily

end SUNGeneratorFamily

/-! ### 3. Bloch / Frobenius Expansion and Structure Constants -/

section BlochExpansion

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, the trace `(X * B).trace` is
real (`(X * B).trace.im = 0`). -/
theorem IsHermitian.im_trace_mul_eq_zero {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (X * B).trace.im = 0 := by
  have hconj : star (X * B).trace = (X * B).trace := by
    calc star (X * B).trace = ((X * B)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (Bᴴ * Xᴴ).trace := by rw [conjTranspose_mul]
      _ = (B * X).trace := by rw [hB.eq, hX.eq]
      _ = (X * B).trace := Matrix.trace_mul_comm B X
  have him : -(X * B).trace.im = (X * B).trace.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, `(X * B).trace` equals the
coercion of its real part. -/
theorem IsHermitian.coe_re_trace_mul {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (((X * B).trace.re : ℝ) : ℂ) = (X * B).trace := by
  apply Complex.ext
  · rfl
  · simp [hX.im_trace_mul_eq_zero hB]

namespace IsSUNGeneratorFamily

private lemma card_pos_of_isSUN {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : 0 < Fintype.card m := by
  have hsq : 0 < Fintype.card m ^ 2 := by
    rw [← hT.card_add_one]
    exact Nat.succ_pos _
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hsq

private lemma card_cast_ne_zero {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : (Fintype.card m : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos_of_isSUN hT))

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
  {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T)

include hT in
/-- The family `Option.elim' (1 : Matrix m m ℂ) T : Option ι → Matrix m m ℂ` is linearly
independent over `ℂ`. -/
theorem linearIndependent_option :
    LinearIndependent ℂ (Option.elim' (1 : Matrix m m ℂ) T) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum x hx
  rcases x with _ | b
  · have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    have hcollapse : ∑ y ∈ s, (g y • Option.elim' (1 : Matrix m m ℂ) T y).trace =
        g none * (Fintype.card m : ℂ) := by
      rw [Finset.sum_eq_single none]
      · simp
      · rintro (_ | a) _ hne
        · exact absurd rfl hne
        · simp [hT.trace_eq_zero a]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at htr
    exact (mul_eq_zero.mp htr).resolve_right (card_cast_ne_zero hT)
  · have hmul := congrArg (fun M ↦ (M * T b).trace) hsum
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.zero_mul, Matrix.trace_zero] at hmul
    have hcollapse : ∑ y ∈ s, ((g y • Option.elim' (1 : Matrix m m ℂ) T y) * T b).trace =
        g (some b) * 2 := by
      rw [Finset.sum_eq_single (some b)]
      · simp [hT.trace_mul_self b]
      · rintro (_ | a) _ hne
        · simp [hT.trace_eq_zero b]
        · have hab : a ≠ b := fun h ↦ hne (congrArg some h)
          simp [hT.trace_mul_of_ne hab]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)

/-- The canonical basis of `Matrix m m ℂ` indexed by `Option ι`, sending `none ↦ 1` and
`some a ↦ T a`. -/
noncomputable def basis : Module.Basis (Option ι) ℂ (Matrix m m ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank hT.linearIndependent_option <| by
    rw [Fintype.card_option, hT.card_add_one, Module.finrank_matrix, Module.finrank_self,
      mul_one, sq]

/-- Underlying function of `IsSUNGeneratorFamily.basis`. -/
theorem coe_basis : ⇑hT.basis = Option.elim' (1 : Matrix m m ℂ) T := by
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `none` is the identity matrix. -/
@[simp]
theorem basis_none : hT.basis none = 1 := by
  rw [coe_basis]
  rfl

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `some a` is `T a`. -/
@[simp]
theorem basis_some (a : ι) : hT.basis (some a) = T a := by
  rw [coe_basis]
  rfl

end IsSUNGeneratorFamily

/-- **Bloch / Frobenius expansion**: any square matrix `X : Matrix m m ℂ` expands uniquely in
the `Option ι` basis attached to an `𝔰𝔲(N)` generator family `T` as
`X = (|m|⁻¹ * X.trace) • 1 + 2⁻¹ • ∑ a, (X * T a).trace • T a`. -/
theorem bloch_expansion {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    X = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
      (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
  classical
  let b := hT.basis
  have hsum : X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := by
    have hr := (b.sum_repr X).symm
    rw [Fintype.sum_option] at hr
    simpa [b] using hr
  have hnone : b.repr X none = (Fintype.card m : ℂ)⁻¹ * X.trace := by
    have htr := congrArg Matrix.trace hsum
    have hsum0 : (∑ a : ι, b.repr X (some a) • T a).trace = 0 := by
      simp [hT.trace_eq_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hsum0, add_zero, smul_eq_mul] at htr
    have hm : (Fintype.card m : ℂ) ≠ 0 := IsSUNGeneratorFamily.card_cast_ne_zero hT
    rw [htr, mul_comm (b.repr X none), inv_mul_cancel_left₀ hm]
  have hsome : ∀ a : ι, b.repr X (some a) = (2⁻¹ : ℂ) * (X * T a).trace := by
    intro a
    have hmul := congrArg (fun M ↦ (M * T a).trace) hsum
    have h1 : ((b.repr X none • (1 : Matrix m m ℂ)) * T a).trace = 0 := by
      simp [hT.trace_eq_zero a]
    have h2 : ((∑ c : ι, b.repr X (some c) • T c) * T a).trace = b.repr X (some a) * 2 := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
      · simp [hT.trace_mul_self a]
      · intro c _ hca
        simp [hT.trace_mul_of_ne hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2, zero_add] at hmul
    rw [hmul, mul_comm (b.repr X (some a)), inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := hsum
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          ∑ a : ι, ((2⁻¹ : ℂ) * (X * T a).trace) • T a := by
        simp_rw [hnone, hsome]
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul]

/-- **Bloch trace product formula**:
`(Y * Z).trace = |m|⁻¹ * Y.trace * Z.trace + 2⁻¹ * ∑ a, (Y * T a).trace * (T a * Z).trace`. -/
theorem trace_mul_eq_bloch {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (Y Z : Matrix m m ℂ) :
    (Y * Z).trace =
      (Fintype.card m : ℂ)⁻¹ * Y.trace * Z.trace +
        (2⁻¹ : ℂ) * ∑ a, (Y * T a).trace * (T a * Z).trace := by
  classical
  have hY := bloch_expansion hT Y
  conv_lhs => rw [hY]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]

end BlochExpansion

section Completeness

private lemma trace_single_apply {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) (c : ℂ) :
    (Matrix.single i j c).trace = if i = j then c else 0 := by
  by_cases h : i = j
  · subst h
    simp [Matrix.trace]
  · simp [Matrix.trace, h]

private lemma trace_single_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (i j k l : m) (a b : ℂ) :
    (Matrix.single i j a * Matrix.single k l b).trace = if j = k ∧ i = l then a * b else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, trace_single_apply]
    by_cases hil : i = l <;> simp [hil]
  · rw [Matrix.single_mul_single_of_ne a i j k hjk b, Matrix.trace_zero]
    simp [hjk]



private lemma trace_single_mul_left {m : Type*} [Fintype m] [DecidableEq m]
    (j l : m) (M : Matrix m m ℂ) :
    (Matrix.single j l (1 : ℂ) * M).trace = M l j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro r _ hrj
    exact Matrix.single_mul_apply_of_ne (1 : ℂ) j l r r hrj M
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma trace_mul_single_right {m : Type*} [Fintype m] [DecidableEq m]
    (k i : m) (M : Matrix m m ℂ) :
    (M * Matrix.single k i (1 : ℂ)).trace = M i k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro r _ hri
    exact Matrix.mul_single_apply_of_ne (1 : ℂ) k i r r hri M
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_entry_mul_entry_eq {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (i j k l : m) :
    ∑ a : ι, T a i k * T a l j =
      2 * ((if l = k ∧ j = i then 1 else 0) -
        (Fintype.card m : ℂ)⁻¹ *
          ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
  let Y : Matrix m m ℂ := Matrix.single j l 1
  let Z : Matrix m m ℂ := Matrix.single k i 1
  have hbl := trace_mul_eq_bloch hT Y Z
  have hYZ : (Y * Z).trace = if l = k ∧ j = i then (1 : ℂ) else 0 := by
    simpa [Y, Z] using trace_single_mul_single j l k i (1 : ℂ) (1 : ℂ)
  have hY_tr : Y.trace = if j = l then 1 else 0 := by
    simpa [Y] using trace_single_apply j l (1 : ℂ)
  have hZ_tr : Z.trace = if k = i then 1 else 0 := by
    simpa [Z] using trace_single_apply k i (1 : ℂ)
  have hsum : ∑ a : ι, (Y * T a).trace * (T a * Z).trace = ∑ a : ι, T a i k * T a l j := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trace_single_mul_left j l (T a), trace_mul_single_right k i (T a), mul_comm]
  rw [hYZ, hY_tr, hZ_tr, hsum] at hbl
  have hsub := eq_sub_of_add_eq' hbl.symm
  have h2 : (2 : ℂ) * (2⁻¹ : ℂ) = 1 := by norm_num
  calc ∑ a : ι, T a i k * T a l j
      = 2 * ((2⁻¹ : ℂ) * ∑ a : ι, T a i k * T a l j) := by
        rw [← mul_assoc, h2, one_mul]
    _ = 2 * ((if l = k ∧ j = i then (1 : ℂ) else 0) -
          (Fintype.card m : ℂ)⁻¹ *
            ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
        rw [hsub, mul_assoc ((Fintype.card m : ℂ)⁻¹)]

/-- **$\mathfrak{su}(N)$ completeness identity**: for any `X : Matrix m m ℂ`,
`∑ a, T a * X * T a = 2 • (X.trace • 1 - |m|⁻¹ • X)`. -/
theorem sum_mul_mul_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    ∑ a, T a * X * T a =
      (2 : ℂ) • (X.trace • (1 : Matrix m m ℂ) - (Fintype.card m : ℂ)⁻¹ • X) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hlhs : (∑ a : ι, ∑ l : m, (∑ k : m, T a i k * X k l) * T a l j) =
      ∑ k : m, ∑ l : m, X k l * (∑ a : ι, T a i k * T a l j) := by
    simp_rw [Finset.sum_mul]
    have hswap : ∀ a : ι, (∑ l : m, ∑ k : m, T a i k * X k l * T a l j) =
        ∑ k : m, ∑ l : m, T a i k * X k l * T a l j := fun a ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hlhs]
  have hstep : ∀ k l : m, X k l * (∑ a : ι, T a i k * T a l j) =
      2 * (X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) -
        2 * (Fintype.card m : ℂ)⁻¹ *
          (X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) := by
    intro k l
    rw [sum_entry_mul_entry_eq hT i j k l]
    ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ k : m, ∑ l : m, X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) =
      X.trace * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hterm2 : (∑ k : m, ∑ l : m,
      X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) = X i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hterm1, hterm2]
  ring

/-- **Quadratic Casimir identity**: summing the squares of the generators of an `𝔰𝔲(N)`
generator family gives `∑ a, T a ^ 2 = (2 * (|m| - |m|⁻¹)) • 1`. -/
theorem sum_sq_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) :
    ∑ a, T a ^ 2 =
      (2 * ((Fintype.card m : ℂ) - (Fintype.card m : ℂ)⁻¹)) • (1 : Matrix m m ℂ) := by
  have h := sum_mul_mul_eq_of_isSUNGeneratorFamily hT (1 : Matrix m m ℂ)
  simp only [Matrix.mul_one, ← sq, Matrix.trace_one] at h
  rw [h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

end Completeness
end Matrix


open MFInterchange Matrix
namespace InterchangePort

theorem generator_family {d : ℕ} (hd : 0 < d) (G : GellMann d) :
    Matrix.IsSUNGeneratorFamily G.gm := by
  refine ⟨?_, G.herm, G.traceless, fun a => ?_, fun a b h => ?_⟩
  · simp only [Fintype.card_fin]
    have := pow_pos hd 2
    omega
  · simpa using G.orth a a
  · simpa [h] using G.orth a b

/-- PaperLib gives the complete local twirl for the mission's full family of
traceless jumps. Adding the identity component cancels its last term. -/
theorem gm_twirl {d : ℕ} (hd : 0 < d) (G : GellMann d)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a, G.gm a * X * G.gm a =
      (2 : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) - (d : ℂ)⁻¹ • X) := by
  simpa using Matrix.sum_mul_mul_eq_of_isSUNGeneratorFamily (generator_family hd G) X

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

/-- Keep all coordinates except one fixed in both matrix indices. -/
def siteBlock {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (x y : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => X (i.insertNth a x) (i.insertNth b y)

private theorem siteOp_insert {d m : ℕ} (i : Fin (m+1)) (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin m → Fin d) (a b : Fin d) :
    siteOp i A (i.insertNth a x) (i.insertNth b y) = if x = y then A a b else 0 := by
  classical
  have h : (∀ j, j ≠ i → i.insertNth (α := fun _ => Fin d) a x j = i.insertNth (α := fun _ => Fin d) b y j) ↔ x = y := by
    constructor
    · intro he
      funext k
      simpa using he (i.succAbove k) (Fin.succAbove_ne _ _)
    · rintro rfl j hj
      obtain ⟨k,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr hj)
      simp
  simp [siteOp,h]

theorem siteBlock_mul_left {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (siteOp i A * X) x y = A * siteBlock i X x y := by
  classical
  ext a b
  change (∑ z, siteOp i A (i.insertNth a x) z * X z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, ite_mul, Finset.sum_ite_eq, siteBlock, Matrix.mul_apply]

theorem siteBlock_mul_right {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (X * siteOp i A) x y = siteBlock i X x y * A := by
  classical
  ext a b
  change (∑ z, X (i.insertNth a x) z * siteOp i A z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, mul_ite, Finset.sum_ite_eq', siteBlock, Matrix.mul_apply]

theorem completed_site_twirl {d m : ℕ} (hd : 0 < d) (G : GellMann d) (i : Fin (m+1))
    (X : Op d (m+1)) :
    (d : ℂ)⁻¹ ^ 2 • X + (2 * (d:ℂ))⁻¹ •
      (∑ a, siteOp i (G.gm a) * X * siteOp i (G.gm a)) = (d:ℂ)⁻¹ • embed i (ptrace i X) := by
  classical
  ext u v
  let x := i.removeNth u
  let y := i.removeNth v
  let a := u i
  let b := v i
  have eu : i.insertNth a x = u := Fin.insertNth_self_removeNth _ _
  have ev : i.insertNth b y = v := Fin.insertNth_self_removeNth _ _
  have hs (k : Fin (d^2-1)) :
      (siteOp i (G.gm k) * X * siteOp i (G.gm k)) u v =
      (G.gm k * siteBlock i X x y * G.gm k) a b := by
    have he := siteBlock_mul_right i (siteOp i (G.gm k) * X) (G.gm k) x y
    rw [siteBlock_mul_left] at he
    simpa [siteBlock,eu,ev] using congrFun₂ he a b
  have ht := congrFun₂ (gm_twirl hd G (siteBlock i X x y)) a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace] at ht
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  change _ = (d:ℂ)⁻¹ * (if a = b then (∑ z, X (i.insertNth z x) (i.insertNth z y)) else 0)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hs]
  rw [ht]
  simp only [siteBlock, Matrix.diag, Matrix.of_apply, eu, ev]
  split_ifs <;> field_simp <;> ring

theorem siteOp_one {d n : ℕ} (i : Fin n) : siteOp (d := d) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem siteOp_smul {d n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

theorem siteOp_herm {d n : ℕ} (i : Fin n) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (siteOp i A).IsHermitian := by
  ext x y
  have hcond : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    Iff.intro (fun h j hj => (h j hj).symm) (fun h j hj => (h j hj).symm)
  simpa [siteOp, Matrix.conjTranspose_apply,hcond,apply_ite] using
    congrArg (fun z : ℂ => if (∀ j, j ≠ i → x j = y j) then z else 0) (hA.apply (x i) (y i))

theorem twirl_eq_sum_ptrace {d m : ℕ} (hd : 0 < d) (G : GellMann d) (X : Op d (m+1)) :
    twirl G X = ∑ i : Fin (m+1), (d : ℂ)⁻¹ • embed i (ptrace i X) := by
  classical
  unfold twirl DaviesMFHeis.jumpTwirl
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  have hroot : ((Real.sqrt (2*d) : ℝ) : ℂ) ^ 2 = (2:ℂ)*d := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2 * (d:ℝ) by positivity)
  have hs : ((Real.sqrt (2*d) : ℂ)⁻¹ * (Real.sqrt (2*d) : ℂ)⁻¹) = (2 * (d:ℂ))⁻¹ := by
    rw [← sq, inv_pow, hroot]
  have hk (k : Fin (d^2-1)) : (MFInterchange.J G i k)ᴴ * X * MFInterchange.J G i k =
      (2*(d:ℂ))⁻¹ • (siteOp i (G.gm k) * X * siteOp i (G.gm k)) := by
    unfold MFInterchange.J
    rw [Matrix.conjTranspose_smul, (siteOp_herm i (G.herm k)).eq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    simpa using hs
  have hid :
      (siteOp i ((d:ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))ᴴ * X *
          siteOp i ((d:ℂ)⁻¹ • 1) = (d:ℂ)⁻¹^2 • X := by
    rw [siteOp_smul, siteOp_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, Matrix.one_mul]
    simp [sq]
  change _ + ∑ k, (MFInterchange.J G i k)ᴴ * X * MFInterchange.J G i k = _
  simp_rw [hk]
  rw [← Finset.smul_sum, hid]
  exact completed_site_twirl hd G i X
end InterchangePort

open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
private theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

private theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

private theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

private theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

end InterchangePort


open MFInterchange Matrix Finset
open QAlgorithms QAlgorithms.Schur
namespace InterchangePort

/-- Trace of a physical isotypic projector in terms of both Schur–Weyl factors. -/
theorem isotypic_dimension {d n : ℕ} (lam : Omega d n) :
    (Pi lam).trace = (dimV lam : ℂ) * (dimW lam : ℂ) := by
  classical
  have hl : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext x y
    simp [leftRegular, Matrix.one_apply]
  have char : spechtCharacter lam 1 = (dimW lam : ℂ) := by
    rw [spechtCharacter, hl, Matrix.one_mul]
    let W := spechtSpace lam
    let B := EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ
    have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun x hx => W.starProjection_eq_self_iff.mpr hx⟩
    have ht := proj.trace
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis] at ht
    change (spechtProjection lam).trace = (Module.finrank ℂ W : ℂ)
    rw [← ht]
    apply congrArg Matrix.trace
    ext x y
    simp [spechtProjection, LinearMap.toMatrix_apply, B, W, QAlgorithms.ket,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr]
  have h := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.2 (1 : Equiv.Perm (Fin n))
  have h1 : tensorPermutation d n 1 = 1 := by ext x y; rfl
  simpa only [h1, Matrix.one_mul, char,Pi,dimV] using h

/-- Trace duality between inserting an identity qudit and tracing out that qudit. -/
theorem trace_embed_mul {d m : ℕ} (i : Fin (m+1)) (A : Op d m) (X : Op d (m+1)) :
    (embed i A * X).trace = (A * ptrace i X).trace := by
  classical
  change (∑ u, ∑ v, embed i A u v * X v u) = ∑ x, ∑ y, A x y * (∑ a, X (i.insertNth a y) (i.insertNth a x))
  let E := i.insertNthEquiv (fun _ => Fin d)
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp E (fun v => embed i A _ v * X v _), Fintype.sum_prod_type]
  simp only [E, Fin.insertNthEquiv, Equiv.coe_fn_mk, embed, Matrix.of_apply,
    Fin.insertNth_apply_same, Fin.removeNth_insertNth, ite_mul, zero_mul, ← Finset.ite_sum_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

end InterchangePort


open MFInterchange Matrix Finset
open scoped ComplexOrder
namespace InterchangePort

private theorem pi_mul_ite {d n : ℕ} (a b : Omega d n) :
    Pi a * Pi b = if a = b then Pi b else 0 := by
  classical
  have h := KWSpectrum.Estimator.eq_2_4_projections a
  by_cases e : a=b
  · subst b; rw [if_pos rfl]; exact h.2.2.1
  · rw [if_neg e]; exact h.2.2.2.1 b (Ne.symm e)

private theorem sum_pick {d n : ℕ} (s : Finset (Omega d n)) (f : Omega d n → ℂ) (b : Omega d n) :
    (∑ a ∈ s, f a • Pi a) * Pi b = if b ∈ s then f b • Pi b else 0 := by
  classical
  simp only [Finset.sum_mul, Matrix.smul_mul, pi_mul_ite, smul_ite, smul_zero, Finset.sum_ite_eq']

private theorem trace_pi_ne {d n : ℕ} (b : Omega d n) : (Pi b).trace ≠ 0 := by
  have hp := KWSpectrum.Estimator.eq_2_4_projections b
  intro hz
  apply hp.1
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((Pi b)ᴴ * Pi b).trace = 0
  rw [show (Pi b)ᴴ = Pi b from hp.2.1, show Pi b * Pi b = Pi b from hp.2.2.1, hz]

private theorem twirl_in_span {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (lam : Omega d n) :
    twirl G (Pi lam) ∈ Submodule.span ℂ (Set.range (Pi (d := d) (n := n))) := by
  rw [← lemma_2_4 d n hd hn]
  change ∀ Y ∈ _, Y * twirl G (Pi lam) = twirl G (Pi lam) * Y
  rintro _ ⟨⟨U,σ⟩,rfl⟩
  let C := Q n U * P d σ
  have hU : C ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (perm_unitary σ)
  have hp := KWSpectrum.Estimator.eq_2_4_projections lam
  have hcomm : Commute (Pi lam) C := (hp.2.2.2.2.2.1 U.val).mul_right (hp.2.2.2.2.2.2.1 σ)
  have fixed : conjQP U σ (Pi lam) = Pi lam := by
    change C * Pi lam * Cᴴ = _
    rw [← hcomm.eq, Matrix.mul_assoc, (show C * Cᴴ = 1 from hU.2), Matrix.mul_one]
  have cov := lemma_2_9 d n hd hn G U σ (Pi lam)
  rw [fixed] at cov
  change twirl G (Pi lam) = C * twirl G (Pi lam) * Cᴴ at cov
  have h := congrArg (· * C) cov
  rw [Matrix.mul_assoc (C * _) Cᴴ C, (show Cᴴ * C = 1 from hU.1), Matrix.mul_one] at h
  exact h.symm

private theorem central_eq {d n : ℕ} {A B : Op d n}
    (hA : A ∈ Submodule.span ℂ (Set.range (Pi (d := d) (n := n))))
    (hB : B ∈ Submodule.span ℂ (Set.range (Pi (d := d) (n := n))))
    (h : ∀ b : Omega d n, (A * Pi b).trace = (B * Pi b).trace) : A = B := by
  classical
  obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
  apply Finset.sum_congr rfl
  intro b _
  have e := h b
  simp only [sum_pick, Finset.mem_univ, if_true, Matrix.trace_smul, smul_eq_mul] at e
  rw [mul_right_cancel₀ (trace_pi_ne b) e]

private theorem ratio_trace {d m : ℕ} (lam : Omega d (m+1)) (a : Omega d m) :
    ((dimV lam : ℂ) / dimV a) * (Pi a).trace =
      ((dimW a : ℂ) / dimW lam) * (Pi lam).trace := by
  have na := trace_pi_ne a
  have nl := trace_pi_ne lam
  rw [isotypic_dimension] at na nl
  have va := left_ne_zero_of_mul na
  have wl := right_ne_zero_of_mul nl
  rw [isotypic_dimension,isotypic_dimension]
  field_simp

private theorem overlap {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (i : Fin (m+1)) (a : Omega d m) (b : Omega d (m+1)) :
    (Pi a * ptrace i (Pi b)).trace =
      (if b ∈ plusSet (m+1) a then ((dimW a : ℂ)/dimW b) else 0) * (Pi b).trace := by
  classical
  rw [Matrix.trace_mul_comm, lemma_B_3 d m hd hm i b, sum_pick]
  have h : a ∈ minusSet b ↔ b ∈ plusSet (m+1) a := by simp [minusSet,plusSet]
  by_cases ha : a ∈ minusSet b
  · rw [if_pos ha, if_pos (h.mp ha), Matrix.trace_smul, smul_eq_mul, ratio_trace]
  · rw [if_neg ha, if_neg (mt h.mpr ha), Matrix.trace_zero, zero_mul]

theorem schur_twirl {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (G : GellMann d) (lam : Omega d (m+1)) :
    twirl G (Pi lam) = (((m+1 : ℕ) : ℂ) / d) • ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) •
      ∑ μ ∈ plusSet (m+1) ν, ((dimW ν : ℂ) / (dimW μ : ℂ)) • Pi μ := by
  classical
  apply central_eq (twirl_in_span hd (by omega) G lam)
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨b,rfl⟩
  intro b
  rw [twirl_eq_sum_ptrace (by omega)]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, trace_embed_mul]
  simp_rw [lemma_B_3 d m hd hm _ lam, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, overlap hd hm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_pick, apply_ite Matrix.trace,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_zero, nsmul_eq_mul]
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [pi_mul_ite, apply_ite Matrix.trace, mul_ite, ite_mul, mul_assoc, *]

end InterchangePort

open MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (lam : Omega d n) :
    twirl G (Pi lam) = ((n : ℂ) / d) • ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) •
      ∑ μ ∈ plusSet n ν, ((dimW ν : ℂ) / (dimW μ : ℂ)) • Pi μ := by
  cases n with
  | zero => omega
  | succ m => exact InterchangePort.schur_twirl hd (by omega) G lam
