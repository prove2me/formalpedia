-- Prove2me | solution 1 for HolevoCQ.theorem_capacity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:08:03.523373+00:00
-- url     : https://prove2.me/submissions/f9b3d09f-d05a-470a-868e-7ad09e13e24d

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_3e.hex_2c.Def_HolevoCQ_holevoChi
import Definitions.hex_a0.hex_8e.Def_HolevoCQ_blockCap
import Definitions.hex_f2.hex_fa.Def_HolevoCQ_capacity
import Theorems.hex_91.hex_8c.Thm_HolevoCQ_superadditive_limit
import Theorems.hex_a4.hex_19.Thm_HolevoCQ_capacity_le_entropy_bound
import Theorems.hex_bb.hex_aa.Thm_HolevoCQ_eq_19
import Theorems.hex_16.hex_ba.Thm_HolevoCQ_eq_4

open Filter Topology QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder Polynomial

private lemma cfc_isHermitian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma vnEntropy_eq_sum_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vnEntropy ρ = -∑ i, hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) := by
  set U : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  unfold vnEntropy
  rw [cfc_isHermitian_eq hρ (fun x => x * Real.logb 2 x)]
  rw [Matrix.trace_mul_cycle]
  change -(Uᴴ * U * Matrix.diagonal (fun i => ((hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) : ℝ) : ℂ))).trace.re = _
  rw [hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma pow_isHermitian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (k : ℕ) :
    ρ ^ k = (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hρ.eigenvalues i) ^ k : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  set U : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hρ.spectral_theorem
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUh]
  | succ k ih =>
    calc ρ ^ (k + 1) = ρ ^ k * ρ := pow_succ ρ k
      _ = U * Matrix.diagonal (fun i => ((hρ.eigenvalues i) ^ k : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ) := by
          rw [ih]
          exact congrArg (_ * ·) hspec
      _ = U * (Matrix.diagonal (fun i => ((hρ.eigenvalues i) ^ k : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hρ.eigenvalues i) ^ (k + 1) : ℂ)) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2

private lemma trace_pow_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (k : ℕ) :
    (ρ ^ k).trace = ∑ i, ((hρ.eigenvalues i) ^ k : ℂ) := by
  set U : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  rw [pow_isHermitian_eq hρ k, Matrix.trace_mul_cycle]
  change (Uᴴ * U * Matrix.diagonal (fun i => ((hρ.eigenvalues i) ^ k : ℂ))).trace = _
  rw [hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private noncomputable def matPoly {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℝ[X]) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ p.support, ((p.coeff k : ℝ) : ℂ) • (ρ ^ k)

private lemma trace_matPoly_re {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℝ[X]) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (matPoly p ρ).trace.re = ∑ i, p.eval (hρ.eigenvalues i) := by
  unfold matPoly
  rw [Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ k ∈ p.support,
      (((p.coeff k : ℝ) : ℂ) • (ρ ^ k)).trace.re =
        ∑ i, p.coeff k * (hρ.eigenvalues i) ^ k := fun k _ => by
    rw [Matrix.trace_smul, smul_eq_mul, trace_pow_isHermitian hρ k,
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_eq_sum]
  rfl

private lemma continuous_matPoly_trace_re {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ[X]) :
    Continuous (fun ρ : Matrix ι ι ℂ => (matPoly p ρ).trace.re) := by
  have h1 : Continuous (fun ρ : Matrix ι ι ℂ => matPoly p ρ) := by
    unfold matPoly
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_const : Continuous fun _ : Matrix ι ι ℂ => ((p.coeff k : ℝ) : ℂ)).smul
      (continuous_pow k : Continuous fun ρ : Matrix ι ι ℂ => ρ ^ k)
  have htr : Continuous (fun M : Matrix ι ι ℂ => M.trace) := by
    change Continuous (fun M : Matrix ι ι ℂ => ∑ i : ι, M i i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp h1)

private lemma eigenvalues_mem_Icc_of_isDensityMatrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i : ι) :
    hρ.1.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have hnn : ∀ j, 0 ≤ hρ.1.isHermitian.eigenvalues j := hρ.1.eigenvalues_nonneg
  have hsum : ∑ j, hρ.1.isHermitian.eigenvalues j = 1 := by
    have htr1 := trace_pow_isHermitian hρ.1.isHermitian 1
    simp only [pow_one] at htr1
    have hre := congrArg Complex.re htr1
    have htr_re : ρ.trace.re = 1 := by rw [hρ.2, Complex.one_re]
    rw [htr_re, Complex.re_sum] at hre
    simpa using hre.symm
  refine ⟨hnn i, ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)

private lemma posSemidef_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef)
    (π : A → ℝ) (hπ : ∀ i, 0 ≤ π i) :
    (avgState S π).PosSemidef := by
  classical
  unfold avgState
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ a
    exact ((hS a).smul h0).add ih

private lemma isDensityMatrix_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (π : A → ℝ) (hπ : π ∈ stdSimplex ℝ A) :
    IsDensityMatrix (avgState S π) := by
  refine ⟨posSemidef_avgState S (fun i => (hS i).1) π hπ.1, ?_⟩
  unfold avgState
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, fun i => (hS i).2, mul_one]
  exact_mod_cast hπ.2

private lemma continuousOn_holevoChi {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    ContinuousOn (holevoChi S) (stdSimplex ℝ A) := by
  have havg_cont : Continuous (avgState S) := by
    unfold avgState
    exact continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
  have hlin_cont : Continuous (fun π : A → ℝ => ∑ i, π i * vnEntropy (S i)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hvn_cont : ContinuousOn (fun π : A → ℝ => vnEntropy (avgState S π)) (stdSimplex ℝ A) := by
    rw [Metric.continuousOn_iff]
    intro π₀ hπ₀ ε hε
    let f : ℝ → ℝ := fun x => x * Real.logb 2 x
    have hf_cont : Continuous f := by
      have hrew : f = fun x => (x * Real.log x) / Real.log 2 := by
        ext x; simp [f, Real.logb, mul_div_assoc]
      rw [hrew]
      exact Real.continuous_mul_log.div_const (Real.log 2)
    have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) + 1 := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf_cont.continuousOn
      (ε / (3 * ((Fintype.card D : ℝ) + 1))) (by positivity)
    have happrox : ∀ π ∈ stdSimplex ℝ A,
        |vnEntropy (avgState S π) - (-(matPoly p (avgState S π)).trace.re)| < ε / 3 := by
      intro π hπ
      have hd : IsDensityMatrix (avgState S π) := isDensityMatrix_avgState S hS π hπ
      have hH : (avgState S π).IsHermitian := hd.1.isHermitian
      rw [vnEntropy_eq_sum_eigenvalues hH, trace_matPoly_re p hH]
      have hrew : -∑ i, hH.eigenvalues i * Real.logb 2 (hH.eigenvalues i) -
          -∑ i, p.eval (hH.eigenvalues i) =
          ∑ i, (p.eval (hH.eigenvalues i) - f (hH.eigenvalues i)) := by
        simp only [f, Finset.sum_sub_distrib]; ring
      rw [hrew]
      calc |∑ i, (p.eval (hH.eigenvalues i) - f (hH.eigenvalues i))|
          ≤ ∑ i : D, |p.eval (hH.eigenvalues i) - f (hH.eigenvalues i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : D, (ε / (3 * ((Fintype.card D : ℝ) + 1))) :=
            Finset.sum_le_sum fun i _ =>
              le_of_lt (hp _ (eigenvalues_mem_Icc_of_isDensityMatrix hd i))
        _ = (Fintype.card D : ℝ) * (ε / (3 * ((Fintype.card D : ℝ) + 1))) := by
            simp
        _ < ((Fintype.card D : ℝ) + 1) * (ε / (3 * ((Fintype.card D : ℝ) + 1))) := by
            gcongr; linarith
        _ = ε / 3 := by field_simp [hDpos.ne']
    have hg_cont : Continuous (fun π : A → ℝ => -(matPoly p (avgState S π)).trace.re) :=
      ((continuous_matPoly_trace_re p).comp havg_cont).neg
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := π₀))
      (ε / 3) (by linarith)
    refine ⟨δ, hδpos, fun π hπ hdist => ?_⟩
    have hg_dist := hδ hdist
    have ha1 := happrox π hπ
    have ha0 := happrox π₀ hπ₀
    rw [Real.dist_eq] at hg_dist ⊢
    have htri : |vnEntropy (avgState S π) - vnEntropy (avgState S π₀)| ≤
        |vnEntropy (avgState S π) - (-(matPoly p (avgState S π)).trace.re)| +
        |(-(matPoly p (avgState S π)).trace.re) - (-(matPoly p (avgState S π₀)).trace.re)| +
        |vnEntropy (avgState S π₀) - (-(matPoly p (avgState S π₀)).trace.re)| := by
      have h1 := abs_sub_le (vnEntropy (avgState S π)) (-(matPoly p (avgState S π)).trace.re)
        (vnEntropy (avgState S π₀))
      have h2 := abs_sub_le (-(matPoly p (avgState S π)).trace.re)
        (-(matPoly p (avgState S π₀)).trace.re) (vnEntropy (avgState S π₀))
      rw [abs_sub_comm (-(matPoly p (avgState S π₀)).trace.re)] at h2
      linarith
    linarith
  exact hvn_cont.sub hlin_cont.continuousOn

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma trace_wordState {A D : Type} [Fintype D]
    (S : A → Matrix D D ℂ) (hTr : ∀ i, (S i).trace = 1) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, wordState, Matrix.of_apply]
  rw [(Fintype.prod_sum (fun (l : Fin n) (d : D) => S (u l) d d)).symm]
  exact Finset.prod_eq_one fun l _ => hTr (u l)

private lemma trace_mul_re_nonneg_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (M * ρ).trace.re := by
  have hMh : M.IsHermitian := hM.isHermitian
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hMspec : M = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hMh.spectral_theorem
  have htrace_eq : (M * ρ).trace =
      (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
    calc (M * ρ).trace
        = ((U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ) * ρ).trace :=
          congrArg (fun X => (X * ρ).trace) hMspec
      _ = (U * (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htrace_eq]
  have htr : (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace =
      ∑ i, (hMh.eigenvalues i : ℂ) * (Uᴴ * ρ * U) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have heig : 0 ≤ hMh.eigenvalues i := hM.eigenvalues_nonneg i
  have hconj : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hdiag : (0 : ℂ) ≤ (Uᴴ * ρ * U) i i := hconj.diag_nonneg
  have hdiag_re : 0 ≤ ((Uᴴ * ρ * U) i i).re := (Complex.le_def.mp hdiag).1
  simpa [Complex.mul_re] using mul_nonneg heig hdiag_re

private lemma posSemidef_sum {ι α : Type} [Fintype ι] [DecidableEq α]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma minError_nonneg {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n N : ℕ) :
    0 ≤ minError S n N := by
  apply Real.sInf_nonneg
  rintro e ⟨c, X, hX, rfl⟩
  unfold avgError
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  have hsub : (1 - X k).PosSemidef := by
    have hEq : (1 : Matrix (Fin n → D) (Fin n → D) ℂ) - X k =
        (1 - ∑ j : Fin N, X j) + ∑ j ∈ Finset.univ.erase k, X j := by
      have hsum : ∑ j : Fin N, X j = X k + ∑ j ∈ Finset.univ.erase k, X j :=
        (Finset.add_sum_erase Finset.univ X (Finset.mem_univ k)).symm
      rw [hsum]
      abel
    rw [hEq]
    exact hX.2.add (posSemidef_sum _ X fun j _ => hX.1 j)
  have hws : (wordState S n (c k)).PosSemidef :=
    posSemidef_wordState S (fun i => (hS i).1) n (c k)
  have htr1 : (wordState S n (c k)).trace = 1 :=
    trace_wordState S (fun i => (hS i).2) n (c k)
  have hnn : 0 ≤ ((1 - X k) * wordState S n (c k)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef hsub hws
  have hdiff : ((1 - X k) * wordState S n (c k)).trace.re =
      1 - effectProb (X k) (wordState S n (c k)) := by
    simp [effectProb, sub_mul, Matrix.trace_sub, htr1]
  linarith

private lemma minError_zero {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (n : ℕ) :
    minError S n 0 = 0 := by
  unfold minError
  have hset : {e : ℝ | ∃ c : Fin 0 → Fin n → A,
      ∃ X : Fin 0 → Matrix (Fin n → D) (Fin n → D) ℂ,
      IsSubPOVM X ∧ e = avgError (fun k => wordState S n (c k)) X} = {0} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, X, -, rfl⟩
      simp [avgError]
    · rintro rfl
      refine ⟨Fin.elim0, Fin.elim0, ?_, by simp [avgError]⟩
      exact ⟨fun k => Fin.elim0 k, by simpa using Matrix.PosSemidef.one⟩
  rw [hset, csInf_singleton]

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    ∃ π₀ ∈ stdSimplex ℝ A,
      (∀ π ∈ stdSimplex ℝ A, holevoChi S π ≤ holevoChi S π₀) ∧
      Tendsto (fun n : ℕ => blockCap S n / n) atTop (𝓝 (holevoChi S π₀)) ∧
      capacity S = holevoChi S π₀ := by
  -- Step 1: Existence of a maximizer π₀ ∈ stdSimplex ℝ A via compactness and continuity
  have hne : (stdSimplex ℝ A).Nonempty := by
    let a₀ : A := Classical.arbitrary A
    refine ⟨fun a => if a = a₀ then 1 else 0, ?_, ?_⟩
    · intro a; dsimp; split_ifs <;> norm_num
    · simp
  obtain ⟨π₀, hπ₀, hmax⟩ :=
    (isCompact_stdSimplex (𝕜 := ℝ) A).exists_isMaxOn hne (continuousOn_holevoChi S hS)
  have hmax' : ∀ π ∈ stdSimplex ℝ A, holevoChi S π ≤ holevoChi S π₀ :=
    fun π hπ => hmax hπ
  have hsup_eq : (⨆ π : stdSimplex ℝ A, holevoChi S π) = holevoChi S π₀ := by
    have : Nonempty (stdSimplex ℝ A) := ⟨⟨π₀, hπ₀⟩⟩
    have hbdd : BddAbove (Set.range fun π : stdSimplex ℝ A => holevoChi S π) :=
      ⟨holevoChi S π₀, by rintro _ ⟨π, rfl⟩; exact hmax' π.1 π.2⟩
    apply le_antisymm
    · exact ciSup_le fun π => hmax' π.1 π.2
    · exact le_ciSup (f := fun π : stdSimplex ℝ A => holevoChi S π) hbdd ⟨π₀, hπ₀⟩
  -- Step 2: Upper bound capacity S ≤ holevoChi S π₀
  have hlim := (HolevoCQ.superadditive_limit S hS).2
  have hC_le : capacity S ≤ holevoChi S π₀ := by
    rw [← hsup_eq]
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [div_le_iff₀ hn_pos]
    have h := HolevoCQ.capacity_le_entropy_bound S hS n
    linarith
  -- Step 3: Lower bound holevoChi S π₀ ≤ capacity S via eq_4 (converse) and eq_19 (direct)
  have hC_ge : holevoChi S π₀ ≤ capacity S := by
    by_contra hlt
    have hlt' : capacity S < holevoChi S π₀ := lt_of_not_ge hlt
    set δ : ℝ := (holevoChi S π₀ - capacity S) / 4 with hδ_def
    have hδ : 0 < δ := by linarith
    have hconverse := (HolevoCQ.eq_4 S hS δ hδ).2
    apply hconverse
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨n₀, hn₀⟩ := HolevoCQ.eq_19 S hS π₀ hπ₀ (η / 8) δ (by linarith) hδ
    have hpow_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * δ))) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * δ))) =
          fun n : ℕ => ((2 : ℝ) ^ (-δ)) ^ n := by
        ext n
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hrew]
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [Metric.tendsto_atTop] at hpow_tendsto
    obtain ⟨n₁, hn₁⟩ := hpow_tendsto (η / 2) (by linarith)
    refine ⟨max n₀ n₁, fun n hn => ?_⟩
    set M : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (minError_nonneg S hS n M)]
    by_cases hM0 : M = 0
    · rw [hM0, minError_zero]
      exact hη
    · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      have h19 := hn₀ n (le_of_max_le_left hn) M hM1
      have hM_le : ((M : ℝ) - 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) := by
        have hfl : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) :=
          Nat.floor_le (by positivity)
        linarith
      have hexp : (n : ℝ) * (capacity S + δ) + -((n : ℝ) * (holevoChi S π₀ - 2 * δ)) =
          -((n : ℝ) * δ) := by
        dsimp [δ]; ring
      have hterm2 : ((M : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π₀ - 2 * δ))) < η / 2 := by
        calc ((M : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π₀ - 2 * δ)))
            ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) *
                (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π₀ - 2 * δ))) :=
              mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ) + -((n : ℝ) * (holevoChi S π₀ - 2 * δ))) :=
              (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (-((n : ℝ) * δ)) := by rw [hexp]
          _ < η / 2 := by
              have hd := hn₁ n (le_of_max_le_right hn)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
              exact hd
      linarith
  have hC_eq : capacity S = holevoChi S π₀ := le_antisymm hC_le hC_ge
  refine ⟨π₀, hπ₀, hmax', ?_, hC_eq⟩
  rwa [← hC_eq]
