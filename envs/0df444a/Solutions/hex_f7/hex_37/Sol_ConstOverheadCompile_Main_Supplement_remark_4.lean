-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.remark_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T22:08:45.522662+00:00
-- url     : https://prove2.me/submissions/6437a520-510c-43ac-a542-bc9824f03abd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
import Definitions.hex_40.hex_e3.Def_ConstOverheadCompile_Main_Supplement_HalvingQuery
import Theorems.hex_7a.hex_29.Thm_ConstOverheadCompile_Main_Supplement_theorem_3
import Theorems.hex_65.hex_14.Thm_ConstOverheadCompile_Main_state_injection
import Theorems.hex_86.hex_99.Thm_ConstOverheadCompile_Main_proposition_16
import Theorems.hex_e8.hex_76.Thm_ConstOverheadCompile_Main_Supplement_phase_halving_four_T

open scoped Kronecker Matrix MatrixOrder ComplexOrder

section Remark4SharedDefs

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

def r4_ket0Anc (a : ℕ) : Qubits a → ℂ :=
  fun z => if z = (fun _ => false) then 1 else 0

def r4_tensorAncVec {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
      χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j)))

def r4_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (n + a))
      (Fin m_ref × Qubits (n + a)) ℂ) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ j : Qubits a, σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)

def r4_liftCircuit {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans w⟩

def r4_liftAncCircuit {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) : Circuit S (n + a) :=
  r4_liftCircuit ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ c

def r4_prependCircuit {S : Set Gate} {N : ℕ}
    (c : Circuit S N)
    (B : AdaptiveCircuit S N) :
    AdaptiveCircuit S N :=
  c.foldr AdaptiveCircuit.gate B

def r4_setWire {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    Qubits N :=
  Function.update x q b

def r4_traceAndSetWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (∑ b : Bool, σ (p₁.1, r4_setWire q b p₁.2) (p₂.1, r4_setWire q b p₂.2)) *
      v (p₁.2 q) * star (v (p₂.2 q))

def r4_HasPureWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) : Prop :=
  r4_traceAndSetWire q v σ = σ

def r4_unitConj {N m_ref : ℕ} (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) * σ *
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ

noncomputable def r4_rotOnWire {N : ℕ} (θ : ℝ) (q : Fin N) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  embedOp (Gate.ofMatrix1 (rot θ)).mat
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)

theorem r4_prependCircuit_maxGates {S : Set Gate} {N : ℕ}
    (c : Circuit S N) (B : AdaptiveCircuit S N) :
    (r4_prependCircuit c B).maxGates = c.size + B.maxGates := by
  induction c with
  | nil => simp [r4_prependCircuit, Circuit.size]
  | cons g cs ih =>
      simp only [r4_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxGates]
      rw [← r4_prependCircuit, ih]
      simp only [Circuit.size, List.length_cons]
      omega

theorem r4_prependCircuit_maxCountIn_le {S : Set Gate} {N : ℕ} (P : Set Gate)
    (c : Circuit S N) (B : AdaptiveCircuit S N) :
    (r4_prependCircuit c B).maxCountIn P ≤ c.size + B.maxCountIn P := by
  induction c with
  | nil => simp [r4_prependCircuit, Circuit.size]
  | cons g cs ih =>
      simp only [r4_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxCountIn]
      rw [← r4_prependCircuit]
      simp only [Circuit.size, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem r4_prependCircuit_maxCountIn_of_disj {S : Set Gate} {N : ℕ} (P : Set Gate)
    (c : Circuit S N) (hc : ∀ g ∈ c, g.gate ∉ P) (B : AdaptiveCircuit S N) :
    (r4_prependCircuit c B).maxCountIn P = B.maxCountIn P := by
  induction c with
  | nil => simp [r4_prependCircuit]
  | cons g cs ih =>
      simp only [r4_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxCountIn]
      rw [← r4_prependCircuit, if_neg (hc g List.mem_cons_self), zero_add]
      exact ih (fun g' hg' => hc g' (List.mem_cons_of_mem g hg'))

theorem r4_liftCircuit_size {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) :
    (r4_liftCircuit w c).size = c.size := by
  simp [r4_liftCircuit, Circuit.size]

theorem r4_liftAncCircuit_size {S : Set Gate} (n : ℕ) {a : ℕ} (c : Circuit S a) :
    (r4_liftAncCircuit n c).size = c.size :=
  r4_liftCircuit_size _ c

end Remark4SharedDefs

section Remark4Step1Helpers

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### Part 1: Hermitian Trace-Norm, Trace-Distance, and CPTP Helpers -/

private lemma r4s1_unitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma r4s1_unitary_conjTranspose_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma r4s1_unitary_conjTranspose_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact r4s1_unitary_conjTranspose_mul hU

private lemma r4s1_trace_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, r4s1_unitary_conjTranspose_mul hU, one_mul]

private lemma r4s1_hermitian_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma r4s1_conj_diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [r4s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := r4s1_unitary_mul_conjTranspose hU

private lemma r4s1_conj_diag_mul_conj_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [r4s1_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma r4s1_traceNorm_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [r4s1_trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma r4s1_traceNorm_eq_trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    r4s1_conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [r4s1_hermitian_spectral hX]
    rw [r4s1_conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, r4s1_trace_conj_unitary hU, Matrix.trace_diagonal,
    r4s1_traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma r4s1_unitary_entry_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [r4s1_unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma r4s1_norm_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ WildeQIT.traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (r4s1_unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) =
      ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [r4s1_hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, r4s1_traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (r4s1_unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma r4s1_re_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ WildeQIT.traceNorm X :=
  (Complex.re_le_norm _).trans (r4s1_norm_trace_unitary_mul_le hX hW)

private lemma r4s1_traceNorm_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  simp [WildeQIT.traceNorm]

private lemma r4s1_traceNorm_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    WildeQIT.traceNorm A = A.trace.re := by
  have h1 : CFC.sqrt (Aᴴ * A) = CFC.abs A := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma r4s1_posSemidef_list_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {l : List (Matrix ι ι ℂ)} (hl : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (hl M (by simp)).add (ih fun N hN => hl N (by simp [hN]))

private lemma r4s1_list_map_kraus_sub {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A B : Matrix ι ι ℂ) :
    (ks.map fun K => K * (A - B) * Kᴴ).sum =
      (ks.map fun K => K * A * Kᴴ).sum - (ks.map fun K => K * B * Kᴴ).sum := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma r4s1_trace_list_map_kraus {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A : Matrix ι ι ℂ) :
    (ks.map fun K => K * A * Kᴴ).sum.trace =
      ((ks.map fun K => Kᴴ * K).sum * A).trace := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
      congr 1
      rw [Matrix.trace_mul_cycle]

private lemma r4s1_trace_mul_conjTranspose_self_re {κ ι : Type} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℂ) :
    (Matrix.trace (M * Mᴴ)).re = ∑ p : κ × ι, ‖M p.1 p.2‖ ^ 2 := by
  have htr : (Matrix.trace (M * Mᴴ)).re = ∑ i : κ, ∑ j : ι, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : M i j * star (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  rw [htr, Fintype.sum_prod_type]

private lemma r4s1_frobenius_cauchy_schwarz {κ ι : Type} [Fintype κ] [Fintype ι]
    (P Q : Matrix κ ι ℂ) :
    ‖Matrix.trace (P * Qᴴ)‖ ≤
      Real.sqrt (Matrix.trace (P * Pᴴ)).re * Real.sqrt (Matrix.trace (Q * Qᴴ)).re := by
  rw [r4s1_trace_mul_conjTranspose_self_re P, r4s1_trace_mul_conjTranspose_self_re Q]
  calc ‖Matrix.trace (P * Qᴴ)‖
      = ‖∑ i : κ, ∑ j : ι, P i j * star (Q i j)‖ := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = ‖∑ p : κ × ι, P p.1 p.2 * star (Q p.1 p.2)‖ := by
          rw [Fintype.sum_prod_type]
    _ ≤ ∑ p : κ × ι, ‖P p.1 p.2 * star (Q p.1 p.2)‖ := norm_sum_le _ _
    _ = ∑ p : κ × ι, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : κ × ι, ‖P p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : κ × ι, ‖Q p.1 p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private lemma r4s1_trace_unitary_mul_frobenius {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Matrix κ κ ℂ} (hS : S ∈ Matrix.unitaryGroup κ ℂ) (M : Matrix κ ι ℂ) :
    (Matrix.trace ((S * M) * (S * M)ᴴ)).re = (Matrix.trace (M * Mᴴ)).re := by
  have h1 : Matrix.trace ((S * M) * (S * M)ᴴ) = Matrix.trace ((S * M)ᴴ * (S * M)) :=
    Matrix.trace_mul_comm _ _
  have h2 : (S * M)ᴴ * (S * M) = Mᴴ * M := by
    calc (S * M)ᴴ * (S * M)
        = Mᴴ * (Sᴴ * S) * M := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [r4s1_unitary_conjTranspose_mul hS, Matrix.mul_one]
  have h3 : Matrix.trace (Mᴴ * M) = Matrix.trace (M * Mᴴ) := Matrix.trace_mul_comm _ _
  rw [h1, h2, h3]

private lemma r4s1_normalize_psd_density {ι : Type} [Fintype ι]
    {M ρ₀ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ₀ : WildeQIT.IsDensityOperator ρ₀) :
    0 ≤ M.trace.re ∧
      ∃ σ : Matrix ι ι ℂ, WildeQIT.IsDensityOperator σ ∧ M = (M.trace.re : ℂ) • σ := by
  have htr_nonneg : 0 ≤ M.trace := hM.trace_nonneg
  have hre_nonneg : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp htr_nonneg).1
  have him_zero : M.trace.im = 0 := (Complex.nonneg_iff.mp htr_nonneg).2.symm
  have htr_coe : (M.trace.re : ℂ) = M.trace := Complex.ext rfl him_zero.symm
  refine ⟨hre_nonneg, ?_⟩
  by_cases hp : M.trace.re = 0
  · refine ⟨ρ₀, hρ₀, ?_⟩
    have htr0 : M.trace = 0 := by rw [← htr_coe, hp]; simp
    have hM0 : M = 0 := hM.trace_eq_zero_iff.mp htr0
    rw [hp]
    simp [hM0]
  · refine ⟨((M.trace.re⁻¹ : ℝ) : ℂ) • M, ?_, ?_⟩
    · refine ⟨hM.smul (Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hre_nonneg, by simp⟩), ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, ← htr_coe]
      norm_cast
      exact inv_mul_cancel₀ hp
    · rw [smul_smul]
      have hmul : (M.trace.re : ℂ) * ((M.trace.re⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hp
      rw [hmul, one_smul]

theorem r4s1_traceDist_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceDist A A = 0 := by
  simp [WildeQIT.traceDist, WildeQIT.traceNorm]

theorem r4s1_traceNorm_add_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := r4s1_traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (r4s1_re_trace_unitary_mul_le hX hS) (r4s1_re_trace_unitary_mul_le hY hS)

theorem r4s1_traceDist_triangle {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    WildeQIT.traceDist A C ≤ WildeQIT.traceDist A B + WildeQIT.traceDist B C := by
  unfold WildeQIT.traceDist
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  exact r4s1_traceNorm_add_le (hA.sub hB) (hB.sub hC)

theorem r4s1_traceNorm_smul_of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((c : ℂ) • X) = c * WildeQIT.traceNorm X := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  apply le_antisymm
  · obtain ⟨S, hS, hnorm⟩ := r4s1_traceNorm_eq_trace_unitary hcX
    rw [hnorm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (r4s1_re_trace_unitary_mul_le hX hS) hc
  · obtain ⟨S, hS, hnorm⟩ := r4s1_traceNorm_eq_trace_unitary hX
    rw [hnorm]
    calc c * (Matrix.trace (S * X)).re
        = (Matrix.trace (S * ((c : ℂ) • X))).re := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ WildeQIT.traceNorm ((c : ℂ) • X) := r4s1_re_trace_unitary_mul_le hcX hS

theorem r4s1_traceNorm_list_sum_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ M ∈ l, M.IsHermitian) :
    WildeQIT.traceNorm l.sum ≤ (l.map WildeQIT.traceNorm).sum := by
  induction l with
  | nil => simp [WildeQIT.traceNorm]
  | cons M ms ih =>
      simp only [List.sum_cons, List.map_cons]
      have hM : M.IsHermitian := hl M List.mem_cons_self
      have hms : ms.sum.IsHermitian := by
        clear ih
        induction ms with
        | nil => exact Matrix.isHermitian_zero
        | cons x xs ihxs =>
            simp only [List.sum_cons]
            exact (hl x (by simp)).add (ihxs fun y hy => by
              rcases List.mem_cons.1 hy with rfl | hy
              · exact hl _ List.mem_cons_self
              · exact hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      have ih' := ih fun x hx => hl x (List.mem_cons_of_mem M hx)
      exact (r4s1_traceNorm_add_le hM hms).trans (add_le_add_right ih' _)

theorem r4s1_traceNorm_sub_posSemidef_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    WildeQIT.traceNorm (A - B) ≤ A.trace.re + B.trace.re := by
  rw [sub_eq_add_neg]
  calc WildeQIT.traceNorm (A + -B)
      ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm (-B) :=
          r4s1_traceNorm_add_le hA.isHermitian hB.isHermitian.neg
    _ = WildeQIT.traceNorm A + WildeQIT.traceNorm B := by rw [r4s1_traceNorm_neg]
    _ = A.trace.re + B.trace.re := by
          rw [r4s1_traceNorm_of_posSemidef hA, r4s1_traceNorm_of_posSemidef hB]

theorem r4s1_isDensityOperator_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ U : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    WildeQIT.IsDensityOperator (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [r4s1_trace_conj_unitary hU, hρ.2]

private theorem r4s1_cptp_traceNorm_le_rect {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X := by
  have hXsa : IsSelfAdjoint X := Matrix.isHermitian_iff_isSelfAdjoint.mp hX
  let Xp : Matrix ι ι ℂ := X⁺
  let Xm : Matrix ι ι ℂ := X⁻
  have hXp : Xp.PosSemidef := Matrix.LE.le.posSemidef (CFC.posPart_nonneg X)
  have hXm : Xm.PosSemidef := Matrix.LE.le.posSemidef (CFC.negPart_nonneg X)
  have hsub : Xp - Xm = X := CFC.posPart_sub_negPart X hXsa
  have hadd : Xp + Xm = CFC.abs X := CFC.posPart_add_negPart X hXsa
  let Yp : Matrix κ κ ℂ := (ks.map fun K => K * Xp * Kᴴ).sum
  let Ym : Matrix κ κ ℂ := (ks.map fun K => K * Xm * Kᴴ).sum
  have hYp : Yp.PosSemidef := r4s1_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXp.mul_mul_conjTranspose_same K
  have hYm : Ym.PosSemidef := r4s1_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXm.mul_mul_conjTranspose_same K
  have hsum : (ks.map fun K => K * X * Kᴴ).sum = Yp + (-Ym) := by
    rw [← hsub, r4s1_list_map_kraus_sub, sub_eq_add_neg]
  have htr_p : Yp.trace = Xp.trace := by
    dsimp [Yp]
    rw [r4s1_trace_list_map_kraus, hks, one_mul]
  have htr_m : Ym.trace = Xm.trace := by
    dsimp [Ym]
    rw [r4s1_trace_list_map_kraus, hks, one_mul]
  have hX_norm : WildeQIT.traceNorm X = Xp.trace.re + Xm.trace.re := by
    have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
      rw [← Matrix.star_eq_conjTranspose]
      rfl
    unfold WildeQIT.traceNorm
    rw [h1, ← hadd, Matrix.trace_add, Complex.add_re]
  rw [hsum]
  calc WildeQIT.traceNorm (Yp + -Ym)
      ≤ WildeQIT.traceNorm Yp + WildeQIT.traceNorm (-Ym) :=
          r4s1_traceNorm_add_le hYp.isHermitian hYm.isHermitian.neg
    _ = WildeQIT.traceNorm Yp + WildeQIT.traceNorm Ym := by
          rw [r4s1_traceNorm_neg]
    _ = Yp.trace.re + Ym.trace.re := by
          rw [r4s1_traceNorm_of_posSemidef hYp, r4s1_traceNorm_of_posSemidef hYm]
    _ = Xp.trace.re + Xm.trace.re := by rw [htr_p, htr_m]
    _ = WildeQIT.traceNorm X := hX_norm.symm

theorem r4s1_cptp_traceNorm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix ι ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X :=
  r4s1_cptp_traceNorm_le_rect ks hks hX

theorem r4s1_proj_decomp_density {m n : ℕ} (q : Fin n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    ∃ (pf pt : ℝ)
      (ρf ρt : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ),
      0 ≤ pf ∧ 0 ≤ pt ∧ pf + pt = 1 ∧
      WildeQIT.IsDensityOperator ρf ∧ WildeQIT.IsDensityOperator ρt ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false)ᴴ =
        (pf : ℂ) • ρf ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true)ᴴ =
        (pt : ℂ) • ρt := by
  let Pf := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false
  let Pt := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true
  let Mf := Pf * ρ * Pfᴴ
  let Mt := Pt * ρ * Ptᴴ
  have hMf : Mf.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pf
  have hMt : Mt.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pt
  obtain ⟨hpf, ρf, hρf, hMf_eq⟩ := r4s1_normalize_psd_density hMf hρ
  obtain ⟨hpt, ρt, hρt, hMt_eq⟩ := r4s1_normalize_psd_density hMt hρ
  have hproj_herm : ∀ b : Bool,
      (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_idem : ∀ b : Bool,
      AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_sum : AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; ext x
    cases x q <;> simp
  have hPf_sq : Pfᴴ * Pf = Pf := by
    dsimp [Pf]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hPt_sq : Ptᴴ * Pt = Pt := by
    dsimp [Pt]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hsum_id : Pfᴴ * Pf + Ptᴴ * Pt = 1 := by
    rw [hPf_sq, hPt_sq]
    dsimp [Pf, Pt]
    rw [← Matrix.kronecker_add, hproj_sum, Matrix.one_kronecker_one]
  have htr_sum : Mf.trace.re + Mt.trace.re = 1 := by
    have htrC : Mf.trace + Mt.trace = 1 := by
      dsimp [Mf, Mt]
      rw [Matrix.trace_mul_cycle Pf ρ Pfᴴ, Matrix.trace_mul_cycle Pt ρ Ptᴴ,
        ← Matrix.trace_add, ← Matrix.add_mul, hsum_id, one_mul, hρ.2]
    simpa [Complex.add_re] using congrArg Complex.re htrC
  exact ⟨Mf.trace.re, Mt.trace.re, ρf, ρt, hpf, hpt, htr_sum, hρf, hρt, hMf_eq, hMt_eq⟩

theorem r4s1_traceDist_density_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₁ σ₂ : Matrix ι ι ℂ}
    (hσ₁ : WildeQIT.IsDensityOperator σ₁) (hσ₂ : WildeQIT.IsDensityOperator σ₂) :
    WildeQIT.traceDist σ₁ σ₂ ≤ 2 := by
  unfold WildeQIT.traceDist
  calc WildeQIT.traceNorm (σ₁ - σ₂)
      ≤ σ₁.trace.re + σ₂.trace.re := r4s1_traceNorm_sub_posSemidef_le hσ₁.1 hσ₂.1
    _ = 1 + 1 := by rw [hσ₁.2, hσ₂.2, Complex.one_re]
    _ = 2 := by norm_num

/-! ### Part 2: Gates, Unitarity, and Circuit Lifting Helpers -/

theorem r4s1_ofMatrix1_isUnitary {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (Gate.ofMatrix1 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix1]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun b => b 0
      invFun := fun b _ => b
      left_inv := fun b => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem r4s1_ofMatrix2_isUnitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix2]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by simp }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

theorem r4s1_hadamard_mem_unitary : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamard * hadamardᴴ = 1
  have hH : hadamardᴴ = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hH, hadamard_mul_self]

theorem r4s1_gateT_mem_unitary : gateT ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change gateT * gateTᴴ = 1
  have hT : gateTᴴ = Matrix.diagonal (fun a => if a then star (Complex.exp (Complex.I * Real.pi / 4)) else 1) := by
    ext x y
    simp only [gateT, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hT, gateT, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      have harg : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem r4s1_cnot_mem_unitary : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cnot * cnotᴴ = 1
  have hC : cnotᴴ = cnot := by
    ext p q
    simp only [cnot, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hpq : p.1 = q.1 ∧ p.2 = xor q.2 q.1
    · have hqp : q.1 = p.1 ∧ q.2 = xor p.2 p.1 := by
        refine ⟨hpq.1.symm, ?_⟩
        rw [hpq.1, hpq.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_pos hpq, if_pos hqp, star_one]
    · have hqp : ¬ (q.1 = p.1 ∧ q.2 = xor p.2 p.1) := by
        intro h
        apply hpq
        refine ⟨h.1.symm, ?_⟩
        rw [h.1, h.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_neg hpq, if_neg hqp, star_zero]
  rw [hC]
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

theorem r4s1_rot_mem_unitary (θ : ℝ) : rot θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rot θ * (rot θ)ᴴ = 1
  have hdiag : (rot θ)ᴴ = Matrix.diagonal (fun x => if x then star (Complex.exp ((θ : ℂ) * Complex.I)) else 1) := by
    ext x y
    simp only [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hdiag, rot, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

theorem r4s1_cliffordT_isUnitary : ∀ g ∈ CliffordT, g.IsUnitary := by
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact r4s1_ofMatrix1_isUnitary r4s1_hadamard_mem_unitary
  · exact r4s1_ofMatrix1_isUnitary r4s1_gateT_mem_unitary
  · exact r4s1_ofMatrix2_isUnitary r4s1_cnot_mem_unitary

theorem r4s1_cliffordTS_isUnitary : ∀ g ∈ CliffordTS, g.IsUnitary := by
  intro g hg
  rcases hg with hg | hg
  · exact r4s1_cliffordT_isUnitary g hg
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    exact r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary (Real.pi / 2))

theorem r4s1_dyadicGates_isUnitary : ∀ g ∈ dyadicGates, g.IsUnitary := by
  intro g hg
  rcases hg with hg | ⟨j, _, rfl⟩
  · exact r4s1_cliffordT_isUnitary g hg
  · exact r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)

theorem r4s1_embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n) :
    embedOp (embedOp M u) w = embedOp M (u.trans w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases hR : ∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a
  · rw [if_pos hR]
    have hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a := by
      intro a ha
      apply hR a
      rintro ⟨c, hc⟩
      exact ha ⟨u c, hc⟩
    have hu : ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b) := by
      intro b hb
      apply hR (w b)
      rintro ⟨c, hc⟩
      exact hb ⟨c, w.injective hc⟩
    rw [if_pos hw]
    change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
      then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = _
    rw [if_pos hu]
  · rw [if_neg hR]
    simp only [not_forall] at hR
    rcases hR with ⟨a, ha, hne⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨b, rfl⟩
      have hbu : b ∉ Set.range u := by
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      by_cases hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a
      · rw [if_pos hw]
        change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
          then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = 0
        rw [if_neg (fun hu => hne (hu b hbu))]
      · rw [if_neg hw]
    · rw [if_neg (fun hw => hne (hw a haw))]

theorem r4s1_embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

theorem r4s1_embedOp_conjTranspose {m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp Mᴴ w = (embedOp M w)ᴴ := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w → z a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

theorem r4s1_embedOp_isUnitary {m n : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits m) ℂ) (w : Fin m ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change M * Mᴴ = 1 at hM
  change embedOp M w * (embedOp M w)ᴴ = 1
  rw [← r4s1_embedOp_conjTranspose, ← r4s1_embedOp_mul, hM, embedOp_one]

theorem r4s1_embedOp_of_gate_eq {n : ℕ} {g₁ g₂ : Gate} (h : g₁ = g₂)
    (w₁ : Fin g₁.arity ↪ Fin n) (w₂ : Fin g₂.arity ↪ Fin n)
    (hw : ∀ i : Fin g₂.arity, w₁ (i.cast (congrArg Gate.arity h).symm) = w₂ i) :
    embedOp g₁.mat w₁ = embedOp g₂.mat w₂ := by
  subst h
  have : w₁ = w₂ := DFunLike.ext w₁ w₂ hw
  subst this
  rfl

theorem r4s1_unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

theorem r4s1_unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (cs : Circuit S n) :
    Circuit.unitary (g :: cs) = Circuit.unitary cs * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

theorem r4s1_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  induction c₁ with
  | nil => simp [r4s1_unitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, r4s1_unitary_cons, ih, r4s1_unitary_cons, Matrix.mul_assoc]

theorem r4s1_circuit_unitary_mem_unitary {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n : ℕ} (c : Circuit S n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => rw [r4s1_unitary_nil]; exact one_mem _
  | cons g cs ih =>
      rw [r4s1_unitary_cons]
      exact mul_mem ih (r4s1_embedOp_isUnitary (hS g.gate g.mem) g.wires)

theorem r4s1_liftCircuit_unitary {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) :
    (r4_liftCircuit w c).unitary = embedOp c.unitary w := by
  induction c with
  | nil => simp [r4_liftCircuit, r4s1_unitary_nil, embedOp_one]
  | cons g cs ih =>
      dsimp only [r4_liftCircuit] at ih ⊢
      rw [List.map_cons, r4s1_unitary_cons, ih]
      change embedOp (Circuit.unitary cs) w * embedOp g.gate.mat (g.wires.trans w) = _
      rw [← r4s1_embedOp_trans, ← r4s1_embedOp_mul, r4s1_unitary_cons]

theorem r4s1_liftAncCircuit_unitary {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) :
    (r4_liftAncCircuit n c).unitary =
      embedOp c.unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ :=
  r4s1_liftCircuit_unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ c

theorem r4s1_foldr_gate_krausList {S : Set Gate} {n : ℕ}
    (cs : Circuit S n) (k : AdaptiveCircuit S n) :
    (cs.foldr AdaptiveCircuit.gate k).krausList =
      k.krausList.map (fun K => K * cs.unitary) := by
  induction cs with
  | nil =>
      rw [List.foldr_nil, r4s1_unitary_nil]
      simp
  | cons g gs ih =>
      simp only [List.foldr_cons, AdaptiveCircuit.krausList, ih, List.map_map]
      refine List.map_congr_left (fun K _ => ?_)
      dsimp only [Function.comp_apply]
      rw [r4s1_unitary_cons, Matrix.mul_assoc]

/-! ### Part 3: Channel & Partial Trace Helpers -/

theorem r4s1_isHermitian_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (M : Matrix ι ι ℂ) :
    (M * X * Mᴴ).IsHermitian := by
  change (M * X * Mᴴ)ᴴ = M * X * Mᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem r4s1_isHermitian_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ A ∈ l, A.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil =>
      change (0 : Matrix ι ι ℂ)ᴴ = 0
      exact Matrix.conjTranspose_zero
  | cons a as ih =>
      simp only [List.sum_cons]
      exact (hl a List.mem_cons_self).add (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

theorem r4s1_channelRef_isHermitian {S : Set Gate} {N m_ref : ℕ}
    (B : AdaptiveCircuit S N)
    {X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ} (hX : X.IsHermitian) :
    (B.channelRef m_ref X).IsHermitian := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine r4s1_isHermitian_list_sum _ ?_
  intro A hA
  rw [List.mem_map] at hA
  rcases hA with ⟨K, _, rfl⟩
  exact r4s1_isHermitian_conj hX _

theorem r4s1_channelRef_posSemidef {S : Set Gate} {N m_ref : ℕ}
    (B : AdaptiveCircuit S N)
    {X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ} (hX : X.PosSemidef) :
    (B.channelRef m_ref X).PosSemidef := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine r4s1_posSemidef_list_sum fun A hA => ?_
  rcases List.mem_map.mp hA with ⟨K, _, rfl⟩
  exact hX.mul_mul_conjTranspose_same _

private theorem r4s1_proj_conjTranspose {n : ℕ} (q : Fin n) (b : Bool) :
    (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private theorem r4s1_proj_mul_self {n : ℕ} (q : Fin n) (b : Bool) :
    AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem r4s1_proj_add {n : ℕ} (q : Fin n) :
    AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h; cases y q <;> simp
  · simp [h]

private theorem r4s1_list_sum_map_mul_left_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    (l.map fun K => A * K * B).sum = A * l.sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]

theorem r4s1_krausList_sum_conj_mul {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) :
    (B.krausList.map fun K => Kᴴ * K).sum = 1 := by
  induction B with
  | done =>
      simp [AdaptiveCircuit.krausList]
  | gate g k ih =>
      have hU : embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        r4s1_embedOp_isUnitary (hS g.gate g.mem) g.wires
      rw [Matrix.mem_unitaryGroup_iff'] at hU
      change (embedOp g.gate.mat g.wires)ᴴ * embedOp g.gate.mat g.wires = 1 at hU
      simp only [AdaptiveCircuit.krausList, List.map_map]
      have hcongr : (k.krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * embedOp g.gate.mat g.wires)) =
          ((k.krausList.map fun x => xᴴ * x).map fun K =>
            (embedOp g.gate.mat g.wires)ᴴ * K * embedOp g.gate.mat g.wires) := by
        rw [List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hcongr, r4s1_list_sum_map_mul_left_right, ih, Matrix.mul_one, hU]
  | measure q k ih =>
      simp only [AdaptiveCircuit.krausList, List.map_append, List.sum_append, List.map_map]
      have hbranch : ∀ b : Bool,
          ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)).sum =
            AdaptiveCircuit.proj q b := by
        intro b
        have hcongr : ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)) =
            (((k b).krausList.map fun x => xᴴ * x).map fun K =>
              (AdaptiveCircuit.proj q b)ᴴ * K * AdaptiveCircuit.proj q b) := by
          rw [List.map_map]
          refine List.map_congr_left (fun x _ => ?_)
          simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hcongr, r4s1_list_sum_map_mul_left_right, ih b, Matrix.mul_one,
          r4s1_proj_conjTranspose, r4s1_proj_mul_self]
      rw [hbranch false, hbranch true, r4s1_proj_add]

private theorem r4s1_list_sum_kronecker_one_left {m n : ℕ}
    (l : List (Matrix (Qubits n) (Qubits n) ℂ)) :
    (l.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).sum =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.kronecker_add]

theorem r4s1_channelRef_kraus_sum_one {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) (m : ℕ) :
    ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K).sum = 1 := by
  have h1 : ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K) =
      ((B.krausList.map fun K => Kᴴ * K).map
        fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun K _ => ?_)
    simp only [Function.comp_apply]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, r4s1_list_sum_kronecker_one_left, r4s1_krausList_sum_conj_mul hS B, Matrix.one_kronecker_one]

theorem r4s1_channelRef_cptp_traceNorm_le {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) (m : ℕ)
    {X : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm (B.channelRef m X) ≤ WildeQIT.traceNorm X := by
  dsimp only [AdaptiveCircuit.channelRef]
  have hmap : (B.krausList.map fun K =>
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * X *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
        fun K => K * X * Kᴴ) := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact r4s1_cptp_traceNorm_le
    (B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)
    (r4s1_channelRef_kraus_sum_one hS B m) hX

theorem r4s1_isDensityOperator_channelRef {S : Set Gate} {n m : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (B.channelRef m ρ) := by
  refine ⟨r4s1_channelRef_posSemidef B hρ.1, ?_⟩
  dsimp only [AdaptiveCircuit.channelRef]
  have hmap : (B.krausList.map fun K =>
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
        fun K => K * ρ * Kᴴ) := by
    rw [List.map_map]; rfl
  rw [hmap, r4s1_trace_list_map_kraus, r4s1_channelRef_kraus_sum_one hS B m, one_mul, hρ.2]

theorem r4s1_channelRef_sub {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (A C : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m A - B.channelRef m C = B.channelRef m (A - C) := by
  dsimp only [AdaptiveCircuit.channelRef]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons]
      have ih' : (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum -
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * C *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum =
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (A - C) *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum := ih
      rw [Matrix.mul_sub, Matrix.sub_mul, ← ih']
      abel

theorem r4s1_channelRef_add {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (A C : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m (A + C) = B.channelRef m A + B.channelRef m C := by
  dsimp only [AdaptiveCircuit.channelRef]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]
      abel

private def r4s1_appendEquiv (n a : ℕ) : Qubits n × Qubits a ≃ Qubits (n + a) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv z := by
    funext k
    induction k using Fin.addCases with
    | left i => simp [Fin.append_left]
    | right j => simp [Fin.append_right]

private theorem r4s1_kron_one_mul_conj_entry {m_ref n₁ n₂ : ℕ}
    (M : Matrix (Qubits n₁) (Qubits n₂) ℂ)
    (T : Matrix (Fin m_ref × Qubits n₂) (Fin m_ref × Qubits n₂) ℂ)
    (i₁ i₂ : Fin m_ref) (y₁ y₂ : Qubits n₁) :
    (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M) * T *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M)ᴴ) (i₁, y₁) (i₂, y₂) =
      ∑ z : Qubits n₂, ∑ w : Qubits n₂,
        M y₁ z * T (i₁, z) (i₂, w) * star (M y₂ w) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have h2 : (∑ s : Fin m_ref, ∑ w : Qubits n₂,
      (∑ r : Fin m_ref, ∑ z : Qubits n₂,
        (if i₁ = r then (1 : ℂ) else 0) * M y₁ z * T (r, z) (s, w)) *
      star ((if i₂ = s then (1 : ℂ) else 0) * M y₂ w)) =
      ∑ w : Qubits n₂, (∑ z : Qubits n₂, M y₁ z * T (i₁, z) (i₂, w)) * star (M y₂ w) := by
    rw [Finset.sum_eq_single i₂]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro s _ hs; simp [hs.symm]
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]

theorem r4s1_partialTraceAnc_zero {n a m_ref : ℕ} :
    r4_partialTraceAnc (0 : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) =
      0 := by
  ext p₁ p₂
  simp [r4_partialTraceAnc]

theorem r4s1_partialTraceAnc_add {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (X + Y) = r4_partialTraceAnc X + r4_partialTraceAnc Y := by
  ext p₁ p₂
  simp [r4_partialTraceAnc, Finset.sum_add_distrib]

theorem r4s1_partialTraceAnc_sub {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (X - Y) = r4_partialTraceAnc X - r4_partialTraceAnc Y := by
  ext p₁ p₂
  simp [r4_partialTraceAnc, Finset.sum_sub_distrib]

theorem r4s1_partialTraceAnc_smul {n a m_ref : ℕ} (c : ℂ)
    (X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (c • X) = c • r4_partialTraceAnc X := by
  ext p₁ p₂
  simp [r4_partialTraceAnc, Finset.mul_sum]

theorem r4s1_partialTraceAnc_list_sum {n a m_ref : ℕ}
    (l : List (Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ)) :
    r4_partialTraceAnc l.sum = (l.map r4_partialTraceAnc).sum := by
  induction l with
  | nil => exact r4s1_partialTraceAnc_zero
  | cons X xs ih =>
      simp only [List.sum_cons, List.map_cons, r4s1_partialTraceAnc_add, ih]

theorem r4s1_isHermitian_partialTraceAnc {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    (r4_partialTraceAnc X).IsHermitian := by
  ext p₁ p₂
  simp only [Matrix.conjTranspose_apply, r4_partialTraceAnc, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : star (X (p₂.1, Fin.append p₂.2 j) (p₁.1, Fin.append p₁.2 j)) =
      Xᴴ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j) := rfl
  rw [hij, hX.eq]

private theorem r4s1_partialTraceAnc_kron_term {n a m_ref : ℕ}
    (K : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_partialTraceAnc
        (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          r4_tensorAncVec (r4_ket0Anc a) ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) =
      ∑ j : Qubits a,
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j) * ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j)ᴴ := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [r4_partialTraceAnc, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r4s1_kron_one_mul_conj_entry K (r4_tensorAncVec (r4_ket0Anc a) ρ)
        i₁ i₂ (Fin.append x₁ j) (Fin.append x₂ j),
      r4s1_kron_one_mul_conj_entry (AdaptiveCircuit.ancillaCompress K j) ρ i₁ i₂ x₁ x₂]
  rw [← Fintype.sum_equiv (r4s1_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      K (Fin.append x₁ j) (Fin.append p.1 p.2) *
        r4_tensorAncVec (r4_ket0Anc a) ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (K (Fin.append x₂ j) w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hket : ∀ (x : Qubits n) (z : Qubits a),
      (r4_ket0Anc a) (fun k => Fin.append x z (Fin.natAdd n k)) =
        if z = (fun _ => false) then 1 else 0 := by
    intro x z
    simp [r4_ket0Anc, Fin.append_right]
  have hinner : ∀ x : Qubits n,
      (∑ z : Qubits a, ∑ w : Qubits (n + a),
        K (Fin.append x₁ j) (Fin.append x z) *
          r4_tensorAncVec (r4_ket0Anc a) ρ (i₁, Fin.append x z) (i₂, w) *
          star (K (Fin.append x₂ j) w)) =
        ∑ w : Qubits (n + a),
          K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
            r4_tensorAncVec (r4_ket0Anc a) ρ
              (i₁, Fin.append x (fun _ => false)) (i₂, w) *
            star (K (Fin.append x₂ j) w) := by
    intro x
    rw [Finset.sum_eq_single (fun _ => false)]
    · intro z _ hz
      refine Finset.sum_eq_zero fun w _ => ?_
      simp only [r4_tensorAncVec, Matrix.of_apply, hket x z, if_neg hz, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_equiv (r4s1_appendEquiv n a) (fun p =>
    K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
      r4_tensorAncVec (r4_ket0Anc a) ρ
        (i₁, Fin.append x (fun _ => false)) (i₂, Fin.append p.1 p.2) *
      star (K (Fin.append x₂ j) (Fin.append p.1 p.2))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [r4_tensorAncVec, r4_ket0Anc, AdaptiveCircuit.ancillaCompress,
      Fin.append_left, Fin.append_right]
  · intro w _ hw
    simp [r4_tensorAncVec, r4_ket0Anc, Fin.append_right, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem r4s1_dataChannelRef_eq {S : Set Gate} {n a : ℕ}
    (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    B.dataChannelRef m_ref ρ =
      r4_partialTraceAnc (B.channelRef m_ref (r4_tensorAncVec (r4_ket0Anc a) ρ)) := by
  dsimp only [AdaptiveCircuit.dataChannelRef, AdaptiveCircuit.channelRef]
  rw [r4s1_partialTraceAnc_list_sum, List.map_map]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← ih]
      congr 1
      exact (r4s1_partialTraceAnc_kron_term K ρ).symm

private theorem r4s1_kron_embedAnc_tensorAncVec {n a m_ref : ℕ}
    (U : Matrix (Qubits a) (Qubits a) ℂ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩) *
      r4_tensorAncVec χ ρ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩)ᴴ =
      r4_tensorAncVec (U.mulVec χ) ρ := by
  let emb : Fin a ↪ Fin (n + a) := ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩
  have hemb_range : ∀ k : Fin (n + a),
      k ∉ Set.range emb ↔ ∃ i : Fin n, Fin.castAdd a i = k := by
    intro k
    constructor
    · intro hk
      induction k using Fin.addCases with
      | left i => exact ⟨i, rfl⟩
      | right j => exact absurd ⟨j, rfl⟩ hk
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      have hlt : (i : ℕ) < n := i.isLt
      have heq : n + (j : ℕ) = (i : ℕ) := by
        simpa [emb, Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val hj
      omega
  have hemb_append : ∀ (y : Qubits (n + a)) (x : Qubits n) (u : Qubits a),
      embedOp U emb y (Fin.append x u) =
        if (fun i => y (Fin.castAdd a i)) = x then U (fun j => y (Fin.natAdd n j)) u else 0 := by
    intro y x u
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ k : Fin (n + a), k ∉ Set.range emb → y k = Fin.append x u k) ↔
        (fun i => y (Fin.castAdd a i)) = x := by
      constructor
      · intro h
        funext i
        rw [h (Fin.castAdd a i) ((hemb_range (Fin.castAdd a i)).mpr ⟨i, rfl⟩), Fin.append_left]
      · intro h k hk
        rcases (hemb_range k).mp hk with ⟨i, rfl⟩
        rw [Fin.append_left, ← h]
    by_cases h : (fun i => y (Fin.castAdd a i)) = x
    · rw [if_pos (hiff.mpr h), if_pos h]
      congr 1
      funext j
      simp [Fin.append_right, emb]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [r4s1_kron_one_mul_conj_entry (embedOp U emb) (r4_tensorAncVec χ ρ) i₁ i₂ y₁ y₂]
  rw [← Fintype.sum_equiv (r4s1_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append p.1 p.2) *
        r4_tensorAncVec χ ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (embedOp U emb y₂ w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : (∑ x : Qubits n, ∑ u : Qubits a, ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append x u) *
        r4_tensorAncVec χ ρ (i₁, Fin.append x u) (i₂, w) *
        star (embedOp U emb y₂ w)) =
      ∑ u : Qubits a, ∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          r4_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w) := by
    rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hemb_append y₁ (fun i => y₁ (Fin.castAdd a i)) u, if_pos rfl]
    · intro x _ hx
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      rw [hemb_append y₁ x u, if_neg hx.symm, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : ∀ u : Qubits a,
      (∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          r4_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w)) =
        ∑ v : Qubits a,
          U (fun j => y₁ (Fin.natAdd n j)) u *
            (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
              χ u * star (χ v)) *
            star (U (fun j => y₂ (Fin.natAdd n j)) v) := by
    intro u
    rw [← Fintype.sum_equiv (r4s1_appendEquiv n a) (fun p =>
      U (fun j => y₁ (Fin.natAdd n j)) u *
        r4_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u)
          (i₂, Fin.append p.1 p.2) *
        star (embedOp U emb y₂ (Fin.append p.1 p.2))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hemb_append y₂ (fun i => y₂ (Fin.castAdd a i)) v, if_pos rfl]
      simp [r4_tensorAncVec, Fin.append_left, Fin.append_right]
    · intro x _ hx
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hemb_append y₂ x v, if_neg hx.symm, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  simp only [r4_tensorAncVec, Matrix.of_apply, Matrix.mulVec, dotProduct]
  calc ∑ u : Qubits a, ∑ v : Qubits a,
        U (fun j => y₁ (Fin.natAdd n j)) u *
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            χ u * star (χ v)) *
          star (U (fun j => y₂ (Fin.natAdd n j)) v)
      = ∑ u : Qubits a,
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            (U (fun j => y₁ (Fin.natAdd n j)) u * χ u)) *
          ∑ v : Qubits a, star (U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul]
          ring
    _ = ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
          (∑ u : Qubits a, U (fun j => y₁ (Fin.natAdd n j)) u * χ u) *
          star (∑ v : Qubits a, U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, star_sum]

theorem r4s1_prependAnc_dataChannelRef {S : Set Gate} {n a : ℕ}
    (cAnc : Circuit S a) (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    (r4_prependCircuit (r4_liftAncCircuit n cAnc) B).dataChannelRef m_ref ρ =
      r4_partialTraceAnc
        (B.channelRef m_ref (r4_tensorAncVec (cAnc.unitary.mulVec (r4_ket0Anc a)) ρ)) := by
  rw [r4s1_dataChannelRef_eq]
  refine congrArg r4_partialTraceAnc ?_
  dsimp only [r4_prependCircuit, AdaptiveCircuit.channelRef]
  rw [r4s1_foldr_gate_krausList, List.map_map]
  have hmap : (B.krausList.map ((fun K => ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
        r4_tensorAncVec (r4_ket0Anc a) ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) ∘
        fun K => K * (r4_liftAncCircuit n cAnc).unitary)) =
      (B.krausList.map fun K =>
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r4_liftAncCircuit n cAnc).unitary) *
            r4_tensorAncVec (r4_ket0Anc a) ρ *
            ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r4_liftAncCircuit n cAnc).unitary)ᴴ) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) := by
    refine List.map_congr_left fun K _ => ?_
    simp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (K * (r4_liftAncCircuit n cAnc).unitary) =
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (r4_liftAncCircuit n cAnc).unitary) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmap, r4s1_liftAncCircuit_unitary, r4s1_kron_embedAnc_tensorAncVec]

private def r4s1_traceKraus {n a m_ref : ℕ} (j : Qubits a) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ :=
  (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
    Matrix.of fun (x : Qubits n) (y : Qubits (n + a)) =>
      if y = Fin.append x j then 1 else 0

private noncomputable def r4s1_traceKrausList (n a m_ref : ℕ) :
    List (Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ) :=
  (Finset.univ : Finset (Qubits a)).toList.map (r4s1_traceKraus (n := n) (m_ref := m_ref))

private theorem r4s1_partialTraceAnc_eq_kraus {n a m_ref : ℕ}
    (X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc X =
      ((r4s1_traceKrausList n a m_ref).map fun K => K * X * Kᴴ).sum := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [r4_partialTraceAnc, Matrix.of_apply, r4s1_traceKrausList, List.map_map]
  have hsum_list : ∀ (l : List (Qubits a)),
      ((l.map (fun j => r4s1_traceKraus (n := n) (m_ref := m_ref) j * X *
        (r4s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ)).sum) (i₁, x₁) (i₂, x₂) =
        (l.map fun j => X (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
        congr 1
        dsimp only [r4s1_traceKraus]
        rw [r4s1_kron_one_mul_conj_entry _ X i₁ i₂ x₁ x₂]
        rw [Finset.sum_eq_single (Fin.append x₁ j)]
        · simp only [Matrix.of_apply, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single (Fin.append x₂ j)]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => K * X * Kᴴ) ∘ r4s1_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        r4s1_traceKraus (n := n) (m_ref := m_ref) j * X *
          (r4s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ) := rfl
  rw [hcomp, hsum_list]
  symm
  exact Finset.sum_map_toList _ _

private theorem r4s1_traceKrausList_sum_conj_mul (n a m_ref : ℕ) :
    ((r4s1_traceKrausList n a m_ref).map fun K => Kᴴ * K).sum = 1 := by
  dsimp only [r4s1_traceKrausList]
  rw [List.map_map]
  have hterm : ∀ j : Qubits a,
      (r4s1_traceKraus (n := n) (m_ref := m_ref) j)ᴴ * r4s1_traceKraus (n := n) (m_ref := m_ref) j =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0) := by
    intro j
    dsimp only [r4s1_traceKraus]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
    congr 1
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [if_pos rfl]
      by_cases hj : (fun k => y₁ (Fin.natAdd n k)) = j
      · rw [if_pos hj]
        rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
        · have hyeq : y₁ = Fin.append (fun i => y₁ (Fin.castAdd a i)) j := by
            rw [← hj]
            exact ((r4s1_appendEquiv n a).right_inv y₁).symm
          rw [if_pos hyeq, mul_one]
          simp
        · intro x _ hx
          have hne : y₁ ≠ Fin.append x j := by
            intro heq
            apply hx
            funext i
            rw [heq, Fin.append_left]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : y₁ ≠ Fin.append x j := by
          intro heq
          apply hj
          funext k
          rw [heq, Fin.append_right]
        simp [hne]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y₁ = Fin.append x j
      · have h2 : y₂ ≠ Fin.append x j := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => Kᴴ * K) ∘ r4s1_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)) := by
    refine List.map_congr_left fun j _ => ?_
    exact hterm j
  rw [hcomp]
  have hsum : ∀ (l : List (Qubits a)),
      (l.map fun j => (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)).sum =
      (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          (l.map fun j => if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Matrix.kronecker_add, ← Matrix.diagonal_add]
  rw [hsum]
  have hdiag : (fun y : Qubits (n + a) =>
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) =
      fun _ => (1 : ℂ) := by
    funext y
    have hsum_eq : ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum =
        ∑ j : Qubits a, if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0 := by
      rw [← Finset.sum_map_toList]
    rw [hsum_eq, Finset.sum_ite_eq Finset.univ (fun k => y (Fin.natAdd n k))]
    simp
  rw [hdiag, Matrix.diagonal_one, Matrix.one_kronecker_one]

theorem r4s1_partialTraceAnc_traceNorm_le {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    WildeQIT.traceNorm (r4_partialTraceAnc X) ≤ WildeQIT.traceNorm X := by
  rw [r4s1_partialTraceAnc_eq_kraus]
  exact r4s1_cptp_traceNorm_le_rect (r4s1_traceKrausList n a m_ref)
    (r4s1_traceKrausList_sum_conj_mul n a m_ref) hX

theorem r4s1_posSemidef_partialTraceAnc {n a m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hσ : σ.PosSemidef) :
    (r4_partialTraceAnc σ).PosSemidef := by
  rw [r4s1_partialTraceAnc_eq_kraus]
  refine r4s1_posSemidef_list_sum fun M hM => ?_
  rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
  exact hσ.mul_mul_conjTranspose_same K

theorem r4s1_trace_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    (r4_partialTraceAnc σ).trace = σ.trace := by
  rw [r4s1_partialTraceAnc_eq_kraus, r4s1_trace_list_map_kraus,
    r4s1_traceKrausList_sum_conj_mul, one_mul]

theorem r4s1_isDensityOperator_partialTraceAnc {n a m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r4_partialTraceAnc σ) :=
  ⟨r4s1_posSemidef_partialTraceAnc hσ.1, (r4s1_trace_partialTraceAnc σ).trans hσ.2⟩

private def r4s1_liftAncMat {n a : ℕ} (χ : Qubits a → ℂ) :
    Matrix (Qubits (n + a)) (Qubits n) ℂ :=
  Matrix.of fun y x =>
    if (fun i => y (Fin.castAdd a i)) = x then χ (fun j => y (Fin.natAdd n j)) else 0

private theorem r4s1_tensorAncVec_eq_conj {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_tensorAncVec χ ρ =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ) * ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ)ᴴ := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [r4s1_kron_one_mul_conj_entry (r4s1_liftAncMat (n := n) χ) ρ i₁ i₂ y₁ y₂]
  rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
  · rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · simp only [r4s1_liftAncMat, Matrix.of_apply, ↓reduceIte, r4_tensorAncVec]
      ring
    · intro x₂ _ hx₂
      simp [r4s1_liftAncMat, hx₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₁ _ hx₁
    refine Finset.sum_eq_zero fun x₂ _ => ?_
    simp [r4s1_liftAncMat, hx₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r4s1_liftAncMat_conjTranspose_mul {n a : ℕ} (χ : Qubits a → ℂ) :
    (r4s1_liftAncMat (n := n) χ)ᴴ * r4s1_liftAncMat (n := n) χ =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, r4s1_liftAncMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv (r4s1_appendEquiv n a) (fun p =>
    star (if p.1 = x₁ then χ p.2 else 0) * (if p.1 = x₂ then χ p.2 else 0)) _ (fun p => by
      simp [r4s1_appendEquiv, Fin.append_left, Fin.append_right])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, mul_one]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · simp [hx]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r4s1_kron_liftAncMat_conjTranspose_mul {n a m_ref : ℕ} (χ : Qubits a → ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ)ᴴ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ) =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, r4s1_liftAncMat_conjTranspose_mul]
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hx : x₁ = x₂ <;> simp [hi, hx]

theorem r4s1_isDensityOperator_tensorAncVec {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (r4_tensorAncVec χ ρ) := by
  rw [r4s1_tensorAncVec_eq_conj]
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, r4s1_kron_liftAncMat_conjTranspose_mul, hχ,
    Complex.ofReal_one, one_smul, one_mul, hρ.2]

private theorem r4s1_tensorAncVec_phase {n a m_ref : ℕ} (Φ : ℝ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_tensorAncVec (fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ z) ρ =
      r4_tensorAncVec χ ρ := by
  ext p₁ p₂
  simp only [r4_tensorAncVec, Matrix.of_apply]
  have hunit : Complex.exp ((Φ : ℂ) * Complex.I) *
      star (Complex.exp ((Φ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp
  rw [star_mul]
  calc ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        (Complex.exp ((Φ : ℂ) * Complex.I) * χ (fun j => p₁.2 (Fin.natAdd n j))) *
        (star (χ (fun j => p₂.2 (Fin.natAdd n j))) * star (Complex.exp ((Φ : ℂ) * Complex.I)))
      = ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
          χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j))) *
          (Complex.exp ((Φ : ℂ) * Complex.I) * star (Complex.exp ((Φ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [hunit, mul_one]

theorem r4s1_channelWithAnc_approx_le {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n a : ℕ}
    (B : AdaptiveCircuit S (n + a))
    {χ₁ χ₂ : Qubits a → ℂ}
    (hχ₁ : (∑ z : Qubits a, ‖χ₁ z‖ ^ 2) = 1)
    (hχ₂ : (∑ z : Qubits a, ‖χ₂ z‖ ^ 2) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (Φ : ℝ)
    (hdist : Real.sqrt (∑ z : Qubits a,
      ‖Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z - χ₂ z‖ ^ 2) ≤ δ)
    (m_ref : ℕ)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist
      (r4_partialTraceAnc (B.channelRef m_ref (r4_tensorAncVec χ₁ ρ)))
      (r4_partialTraceAnc (B.channelRef m_ref (r4_tensorAncVec χ₂ ρ))) ≤ 2 * δ := by
  let χ₁' : Qubits a → ℂ := fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z
  have hχ₁' : (∑ z : Qubits a, ‖χ₁' z‖ ^ 2) = 1 := by
    calc ∑ z : Qubits a, ‖χ₁' z‖ ^ 2
        = ∑ z : Qubits a, ‖χ₁ z‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            simp [χ₁', Complex.norm_exp_ofReal_mul_I]
      _ = 1 := hχ₁
  have hten₁ : r4_tensorAncVec χ₁' ρ = r4_tensorAncVec χ₁ ρ :=
    r4s1_tensorAncVec_phase Φ χ₁ ρ
  rw [← hten₁]
  let M₁ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ₁'
  let M₂ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) χ₂
  let Δ := r4_tensorAncVec χ₁' ρ - r4_tensorAncVec χ₂ ρ
  have hΔ_eq : Δ = M₁ * ρ * M₁ᴴ - M₂ * ρ * M₂ᴴ := by
    dsimp [Δ, M₁, M₂]
    rw [r4s1_tensorAncVec_eq_conj (n := n) χ₁' ρ, r4s1_tensorAncVec_eq_conj (n := n) χ₂ ρ]
  have hΔ_herm : Δ.IsHermitian :=
    (hρ.1.mul_mul_conjTranspose_same M₁).isHermitian.sub
      (hρ.1.mul_mul_conjTranspose_same M₂).isHermitian |> fun h => by
        rw [← hΔ_eq] at h; exact h
  have hΔ_bound : WildeQIT.traceNorm Δ ≤ 2 * δ := by
    obtain ⟨S_u, hS_u, hnorm⟩ := r4s1_traceNorm_eq_trace_unitary hΔ_herm
    rw [hnorm]
    let R := CFC.sqrt ρ
    have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
    have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
    have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
    have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
    let A := (M₁ - M₂) * R
    let B₁ := M₁ * R
    let B₂ := M₂ * R
    have hΔ_fac : Δ = A * B₁ᴴ + B₂ * Aᴴ := by
      rw [hΔ_eq]
      dsimp [A, B₁, B₂]
      conv_lhs => rw [← hRRH]
      simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.mul_assoc]
      abel
    have hM₁_iso : M₁ᴴ * M₁ = 1 := by
      dsimp [M₁]
      rw [r4s1_kron_liftAncMat_conjTranspose_mul, hχ₁', Complex.ofReal_one, one_smul]
    have hM₂_iso : M₂ᴴ * M₂ = 1 := by
      dsimp [M₂]
      rw [r4s1_kron_liftAncMat_conjTranspose_mul, hχ₂, Complex.ofReal_one, one_smul]
    have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
      rw [hRRH, hρ.2, Complex.one_re]
    have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
      have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
        dsimp [B₁]
        calc (M₁ * R)ᴴ * (M₁ * R) = Rᴴ * (M₁ᴴ * M₁) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₁_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hF_B₂ : (Matrix.trace (B₂ * B₂ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₂ * B₂ᴴ) = Matrix.trace (B₂ᴴ * B₂) := Matrix.trace_mul_comm _ _
      have h2 : B₂ᴴ * B₂ = Rᴴ * R := by
        dsimp [B₂]
        calc (M₂ * R)ᴴ * (M₂ * R) = Rᴴ * (M₂ᴴ * M₂) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₂_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hMdiff : M₁ - M₂ =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z) := by
      ext ⟨i₁, y₁⟩ ⟨i₂, x₂⟩
      by_cases h : i₁ = i₂
      · subst h
        simp only [M₁, M₂, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte,
          one_mul, r4s1_liftAncMat, Matrix.of_apply]
        split_ifs <;> simp
      · simp [M₁, M₂, h]
    have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ δ ^ 2 := by
      have h1 : Matrix.trace (A * Aᴴ) = Matrix.trace (Aᴴ * A) := Matrix.trace_mul_comm _ _
      have h2 : Aᴴ * A = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
        dsimp [A]
        rw [hMdiff]
        calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r4s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)ᴴ *
              (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r4s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)
            = Rᴴ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r4s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))ᴴ *
              ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                r4s1_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * (((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • 1) * R := by
                rw [r4s1_kron_liftAncMat_conjTranspose_mul]
          _ = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, hRRH, hρ.2, mul_one,
        Complex.ofReal_re]
      have hsq : Real.sqrt (∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun z _ => sq_nonneg _)] at hsq
    have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ δ := by
      calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
          ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hF_A
        _ = δ := Real.sqrt_sq hδ
    have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
              Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
              r4s1_frobenius_cauchy_schwarz (S_u * A) B₁
        _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
              rw [r4s1_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
        _ ≤ δ := by rwa [mul_one]
    have hterm2 : ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * B₂) * (S_u * B₂)ᴴ)).re *
              Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
              r4s1_frobenius_cauchy_schwarz (S_u * B₂) A
        _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
              rw [r4s1_trace_unitary_mul_frobenius hS_u, hF_B₂, Real.sqrt_one]
        _ ≤ δ := by rwa [one_mul]
    have htr_SΔ : Matrix.trace (S_u * Δ) =
        Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ) := by
      rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
        ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u B₂ Aᴴ]
    calc (Matrix.trace (S_u * Δ)).re
        ≤ ‖Matrix.trace (S_u * Δ)‖ := Complex.re_le_norm _
      _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ)‖ := by rw [htr_SΔ]
      _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hterm1 hterm2
      _ = 2 * δ := by ring
  unfold WildeQIT.traceDist
  rw [← r4s1_partialTraceAnc_sub, r4s1_channelRef_sub]
  have hcptp := r4s1_channelRef_cptp_traceNorm_le hS B m_ref hΔ_herm
  exact (r4s1_partialTraceAnc_traceNorm_le (r4s1_channelRef_isHermitian B hΔ_herm)).trans
    (hcptp.trans hΔ_bound)

private lemma r4s1_norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h_eq : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [h_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [hcos, hsc]
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [show 4 * Real.sin (θ / 2) ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hnorm_eq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_two]; ring
  linarith

theorem r4s1_traceDist_unitConj_rotOnWire_le {N m_ref : ℕ} (θ : ℝ) (q : Fin N)
    {ρ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist (r4_unitConj (r4_rotOnWire θ q) ρ) ρ ≤ 2 * |θ| := by
  let U_rot := r4_rotOnWire θ q
  have hU_rot_unit : U_rot ∈ Matrix.unitaryGroup (Qubits N) ℂ :=
    r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary θ)) _
  let U : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
    (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U_rot
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin m_ref × Qubits N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    dsimp [U]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, r4s1_unitary_mul_conjTranspose hU_rot_unit, Matrix.one_kronecker_one]
  have hΔ_herm : (U * ρ * Uᴴ - ρ).IsHermitian :=
    (hρ.1.mul_mul_conjTranspose_same U).isHermitian.sub hρ.1.isHermitian
  obtain ⟨S_u, hS_u, hnorm⟩ := r4s1_traceNorm_eq_trace_unitary hΔ_herm
  unfold WildeQIT.traceDist
  change WildeQIT.traceNorm (U * ρ * Uᴴ - ρ) ≤ 2 * |θ|
  rw [hnorm]
  let R := CFC.sqrt ρ
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
  let A := (U - 1) * R
  let B₁ := U * R
  have hΔ_fac : U * ρ * Uᴴ - ρ = A * B₁ᴴ + R * Aᴴ := by
    dsimp [A, B₁]
    conv_lhs => rw [← hRRH]
    simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
    rw [hRRH, hρ.2, Complex.one_re]
  have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
    have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
    have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
      dsimp [B₁]
      calc (U * R)ᴴ * (U * R) = Rᴴ * (Uᴴ * U) * R := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Rᴴ * R := by rw [r4s1_unitary_conjTranspose_mul hU_unit, Matrix.mul_one]
    rw [h1, h2, Matrix.trace_mul_comm, hF_R]
  have hU_diag : U = Matrix.diagonal (fun p : Fin m_ref × Qubits N =>
      if p.2 q then Complex.exp ((θ : ℂ) * Complex.I) else 1) := by
    have hrot_app : ∀ y x : Qubits N,
        r4_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
      intro y x
      change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
      simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply]
      have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
      rw [hq0]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [if_neg hyx]
        by_cases h1 : ∀ a : Fin N, a ∉ Set.range
            (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = x a
        · rw [if_pos h1]
          have hne : y q ≠ x q := by
            intro hq; apply hyx; funext a
            by_cases ha : a = q
            · subst ha; exact hq
            · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
          simp [rot, hne]
        · rw [if_neg h1]
    ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    have hU_ent : U (r₁, y₁) (r₂, y₂) =
        (if r₁ = r₂ then (1 : ℂ) else 0) * r4_rotOnWire θ q y₁ y₂ := by
      change ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) r₁ r₂) * U_rot y₁ y₂ = _
      rw [Matrix.one_apply]
    rw [hU_ent, hrot_app]
    simp only [Matrix.diagonal_apply, rot]
    by_cases hr : r₁ = r₂ <;> by_cases hy : y₁ = y₂ <;> simp [hr, hy]
  let d' : Fin m_ref × Qubits N → ℂ := fun p =>
    if p.2 q then Complex.exp ((θ : ℂ) * Complex.I) - 1 else 0
  have hU_sub : U - 1 = Matrix.diagonal d' := by
    ext p₁ p₂
    rw [hU_diag]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, d']
    by_cases hp : p₁ = p₂
    · subst hp; simp; split_ifs <;> ring
    · simp [hp]
  have hd'_le : ∀ p, ‖d' p‖ ≤ |θ| := by
    intro p; dsimp [d']
    split_ifs
    · exact r4s1_norm_exp_mul_I_sub_one_le θ
    · simp
  have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ |θ| ^ 2 := by
    rw [r4s1_trace_mul_conjTranspose_self_re A]
    have hA_entry : ∀ p k, A p k = d' p * R p k := by
      intro p k
      dsimp [A]
      rw [hU_sub, Matrix.diagonal_mul]
    have hR_norm : ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖R p k‖ ^ 2 = 1 := by
      have h0 : (Matrix.trace (R * Rᴴ)).re =
          ∑ p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N), ‖R p.1 p.2‖ ^ 2 :=
        r4s1_trace_mul_conjTranspose_self_re R
      rw [hF_R] at h0
      rw [← Fintype.sum_prod_type (f := fun p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N) => ‖R p.1 p.2‖ ^ 2)]
      exact h0.symm
    calc ∑ p : (Fin m_ref × Qubits N) × (Fin m_ref × Qubits N), ‖A p.1 p.2‖ ^ 2
        = ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖d' p * R p k‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hA_entry p k]
      _ = ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖d' p‖ ^ 2 * ‖R p k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, mul_pow]
      _ ≤ ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, |θ| ^ 2 * ‖R p k‖ ^ 2 := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hd'_le p) 2) (sq_nonneg _)
      _ = |θ| ^ 2 * ∑ p : Fin m_ref × Qubits N, ∑ k : Fin m_ref × Qubits N, ‖R p k‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
      _ = |θ| ^ 2 := by rw [hR_norm, mul_one]
  have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ |θ| := by
    calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
        ≤ Real.sqrt (|θ| ^ 2) := Real.sqrt_le_sqrt hF_A
      _ = |θ| := Real.sqrt_sq (abs_nonneg θ)
  have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
            Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
            r4s1_frobenius_cauchy_schwarz (S_u * A) B₁
      _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
            rw [r4s1_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
      _ ≤ |θ| := by rwa [mul_one]
  have hterm2 : ‖Matrix.trace ((S_u * R) * Aᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * R) * Aᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * R) * (S_u * R)ᴴ)).re *
            Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
            r4s1_frobenius_cauchy_schwarz (S_u * R) A
      _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
            rw [r4s1_trace_unitary_mul_frobenius hS_u, hF_R, Real.sqrt_one]
      _ ≤ |θ| := by rwa [one_mul]
  have htr_SΔ : Matrix.trace (S_u * (U * ρ * Uᴴ - ρ)) =
      Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * R) * Aᴴ) := by
    rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
      ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u R Aᴴ]
  calc (Matrix.trace (S_u * (U * ρ * Uᴴ - ρ))).re
      ≤ ‖Matrix.trace (S_u * (U * ρ * Uᴴ - ρ))‖ := Complex.re_le_norm _
    _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * R) * Aᴴ)‖ := by rw [htr_SΔ]
    _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * R) * Aᴴ)‖ := norm_add_le _ _
    _ ≤ |θ| + |θ| := add_le_add hterm1 hterm2
    _ = 2 * |θ| := by ring

end Remark4Step1Helpers

section Remark4Step2Helpers

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-! ### Norm-square identities -/

theorem r4s2_norm_sq_basisVec (b : Bool) :
    ‖basisVec b false‖ ^ 2 + ‖basisVec b true‖ ^ 2 = 1 := by
  cases b <;> simp [basisVec]

theorem r4s2_norm_sq_plusVec :
    ‖plusVec false‖ ^ 2 + ‖plusVec true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [plusVec, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

theorem r4s2_resourceVec_false (θ : ℝ) :
    resourceVec θ false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

theorem r4s2_resourceVec_true (θ : ℝ) :
    resourceVec θ true = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

theorem r4s2_norm_sq_resourceVec (θ : ℝ) :
    ‖resourceVec θ false‖ ^ 2 + ‖resourceVec θ true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [r4s2_resourceVec_false, r4s2_resourceVec_true]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem r4s2_sum_bool_mul_star {v : Bool → ℂ} (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (∑ b : Bool, v b * star (v b)) = 1 := by
  rw [Fintype.sum_bool]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul (v false), hmul (v true), ← Complex.ofReal_add, add_comm, hv, Complex.ofReal_one]

/-! ### Wire manipulation and pure-wire lemmas -/

theorem r4s2_setWire_self {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    r4_setWire q b x q = b := by
  dsimp only [r4_setWire]
  exact Function.update_self q b x

theorem r4s2_setWire_of_ne {N : ℕ} {q a : Fin N} (h : a ≠ q) (b : Bool) (x : Qubits N) :
    r4_setWire q b x a = x a := by
  dsimp only [r4_setWire]
  exact Function.update_of_ne h b x

theorem r4s2_setWire_idem {N : ℕ} (q : Fin N) (b b' : Bool) (x : Qubits N) :
    r4_setWire q b (r4_setWire q b' x) = r4_setWire q b x := by
  funext a
  by_cases ha : a = q <;> simp [r4_setWire, ha]

theorem r4s2_setWire_comm {N : ℕ} {q q' : Fin N} (h : q ≠ q') (b b' : Bool) (x : Qubits N) :
    r4_setWire q b (r4_setWire q' b' x) = r4_setWire q' b' (r4_setWire q b x) := by
  funext a
  by_cases haq : a = q
  · subst haq; simp [r4_setWire, h]
  · by_cases haq' : a = q'
    · subst haq'; simp [r4_setWire, h.symm]
    · simp [r4_setWire, haq, haq']

private def r4s2_swapBit {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) : Qubits N :=
  r4_setWire q (if x q = c then d else if x q = d then c else x q) x

private theorem r4s2_swapBit_invol {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    r4s2_swapBit q c d (r4s2_swapBit q c d x) = x := by
  funext a
  by_cases ha : a = q
  · subst ha
    cases hx : x a <;> cases c <;> cases d <;> simp [r4s2_swapBit, r4s2_setWire_self, hx]
  · simp [r4s2_swapBit, r4s2_setWire_of_ne ha]

private theorem r4s2_swapBit_apply_eq_iff {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    r4s2_swapBit q c d x q = d ↔ x q = c := by
  simp only [r4s2_swapBit, r4s2_setWire_self]
  cases hxc : x q <;> cases hc : c <;> cases hd : d <;> simp

theorem r4s2_hasPureWire_traceAndSet_self {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_HasPureWire q v (r4_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_self, r4s2_setWire_idem]
  have hsum : (∑ b : Bool, (∑ b' : Bool, σ (p₁.1, r4_setWire q b' p₁.2) (p₂.1, r4_setWire q b' p₂.2)) *
      v b * star (v b)) =
      (∑ b' : Bool, σ (p₁.1, r4_setWire q b' p₁.2) (p₂.1, r4_setWire q b' p₂.2)) *
        (∑ b : Bool, v b * star (v b)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum, r4s2_sum_bool_mul_star hv, mul_one]

theorem r4s2_hasPureWire_traceAndSet_other {N m_ref : ℕ} {q q' : Fin N} (hq : q ≠ q')
    (v u : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : r4_HasPureWire q' u σ) :
    r4_HasPureWire q' u (r4_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_of_ne hq]
  have h1 : ∀ b b' : Bool,
      σ (p₁.1, r4_setWire q b (r4_setWire q' b' p₁.2))
        (p₂.1, r4_setWire q b (r4_setWire q' b' p₂.2)) =
      σ (p₁.1, r4_setWire q' b' (r4_setWire q b p₁.2))
        (p₂.1, r4_setWire q' b' (r4_setWire q b p₂.2)) := by
    intro b b'
    rw [r4s2_setWire_comm hq, r4s2_setWire_comm hq]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ b : Bool,
      (∑ b' : Bool, σ (p₁.1, r4_setWire q' b' (r4_setWire q b p₁.2))
        (p₂.1, r4_setWire q' b' (r4_setWire q b p₂.2))) *
          u (p₁.2 q') * star (u (p₂.2 q')) =
      σ (p₁.1, r4_setWire q b p₁.2) (p₂.1, r4_setWire q b p₂.2) := by
    intro b
    have := congrFun (congrFun hσ (p₁.1, r4_setWire q b p₁.2)) (p₂.1, r4_setWire q b p₂.2)
    simpa [r4_traceAndSetWire, r4s2_setWire_of_ne hq.symm] using this
  have hsum : (∑ x : Bool, (∑ y : Bool, σ (p₁.1, r4_setWire q' x (r4_setWire q y p₁.2))
        (p₂.1, r4_setWire q' x (r4_setWire q y p₂.2)))) *
      v (p₁.2 q) * star (v (p₂.2 q)) * u (p₁.2 q') * star (u (p₂.2 q')) =
      (∑ y : Bool, (∑ x : Bool, σ (p₁.1, r4_setWire q' x (r4_setWire q y p₁.2))
        (p₂.1, r4_setWire q' x (r4_setWire q y p₂.2))) * u (p₁.2 q') * star (u (p₂.2 q'))) *
      v (p₁.2 q) * star (v (p₂.2 q)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => by ring))
  rw [hsum]
  simp_rw [h2]

theorem r4s2_hasPureWire_tensorAncVec_of_factor {n a m_ref : ℕ}
    (k : Fin a) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (χ : Qubits a → ℂ) (rest : Qubits a → ℂ)
    (hχ : ∀ z, χ z = v (z k) * rest z)
    (hrest : ∀ b z, rest (r4_setWire k b z) = rest z)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_HasPureWire (Fin.natAdd n k) v (r4_tensorAncVec χ ρ) := by
  ext p₁ p₂
  simp only [r4_traceAndSetWire, r4_tensorAncVec, Matrix.of_apply]
  have hcast : ∀ b (x : Qubits (n + a)) (i : Fin n),
      r4_setWire (Fin.natAdd n k) b x (Fin.castAdd a i) = x (Fin.castAdd a i) := by
    intro b x i
    apply r4s2_setWire_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hnat : ∀ b (x : Qubits (n + a)),
      (fun j : Fin a => r4_setWire (Fin.natAdd n k) b x (Fin.natAdd n j)) =
        r4_setWire k b (fun j : Fin a => x (Fin.natAdd n j)) := by
    intro b x
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [r4s2_setWire_self]
    · have hne : Fin.natAdd n j ≠ Fin.natAdd n k := fun h => hjk (Fin.natAdd_injective a n h)
      simp [r4s2_setWire_of_ne hne, r4s2_setWire_of_ne hjk]
  have hterm : ∀ b : Bool,
      ρ (p₁.1, fun i => r4_setWire (Fin.natAdd n k) b p₁.2 (Fin.castAdd a i))
          (p₂.1, fun i => r4_setWire (Fin.natAdd n k) b p₂.2 (Fin.castAdd a i)) *
        χ (fun j => r4_setWire (Fin.natAdd n k) b p₁.2 (Fin.natAdd n j)) *
        star (χ (fun j => r4_setWire (Fin.natAdd n k) b p₂.2 (Fin.natAdd n j))) =
      (ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        rest (fun j => p₁.2 (Fin.natAdd n j)) *
        star (rest (fun j => p₂.2 (Fin.natAdd n j)))) *
        (v b * star (v b)) := by
    intro b
    simp_rw [hcast, hnat, hχ, r4s2_setWire_self, hrest, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, r4s2_sum_bool_mul_star hv, mul_one]
  rw [hχ (fun j => p₁.2 (Fin.natAdd n j)), hχ (fun j => p₂.2 (Fin.natAdd n j))]
  simp only [star_mul']
  ring

theorem r4s2_traceAndSetWire_smul {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (c : ℂ) (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_traceAndSetWire q v (c • σ) = c • r4_traceAndSetWire q v σ := by
  ext p₁ p₂
  simp only [r4_traceAndSetWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem r4s2_traceAndSetWire_add {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_traceAndSetWire q v (σ₁ + σ₂) =
      r4_traceAndSetWire q v σ₁ + r4_traceAndSetWire q v σ₂ := by
  ext p₁ p₂
  simp only [r4_traceAndSetWire, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  ring

theorem r4s2_traceAndSetWire_comm {N m_ref : ℕ} {q₁ q₂ : Fin N} (hne : q₁ ≠ q₂)
    (v₁ v₂ : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_traceAndSetWire q₁ v₁ (r4_traceAndSetWire q₂ v₂ σ) =
      r4_traceAndSetWire q₂ v₂ (r4_traceAndSetWire q₁ v₁ σ) := by
  have hupd : ∀ (x : Qubits N) (b₁ b₂ : Bool),
      Function.update (Function.update x q₁ b₁) q₂ b₂ =
        Function.update (Function.update x q₂ b₂) q₁ b₁ := by
    intro x b₁ b₂
    funext a
    by_cases h1 : a = q₁ <;> by_cases h2 : a = q₂ <;>
      simp [h1, h2, hne, hne.symm]
  ext p₁ p₂
  simp only [r4_traceAndSetWire, Matrix.of_apply, r4_setWire,
    Function.update_of_ne hne.symm, Function.update_of_ne hne, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [hupd p₁.2 b₁ b₂, hupd p₂.2 b₁ b₂]
  ring

theorem r4s2_unitConj_apply {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (r₁ r₂ : Fin m_ref) (y₁ y₂ : Qubits N) :
    r4_unitConj U σ (r₁, y₁) (r₂, y₂) =
      ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        U y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (U y₂ x₂) := by
  simp only [r4_unitConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_comm]
  have h1 : (∑ x₂ : Qubits N, ∑ r'' : Fin m_ref,
      (∑ r' : Fin m_ref, ∑ x₁ : Qubits N,
        (if r₁ = r' then 1 else 0) * U y₁ x₁ * σ (r', x₁) (r'', x₂)) *
        (star (if r₂ = r'' then (1 : ℂ) else 0) * star (U y₂ x₂))) =
      ∑ x₂ : Qubits N,
        (∑ x₁ : Qubits N, U y₁ x₁ * σ (r₁, x₁) (r₂, x₂)) * star (U y₂ x₂) := by
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Fintype.sum_eq_single r₂ (fun r'' hr'' => by simp [hr''.symm])]
    simp only [↓reduceIte, star_one, one_mul]
    congr 1
    rw [Fintype.sum_eq_single r₁ (fun r' hr' => by simp [hr'.symm])]
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Finset.sum_mul]

theorem r4s2_unitConj_one {N m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj (1 : Matrix (Qubits N) (Qubits N) ℂ) σ = σ := by
  simp [r4_unitConj]

theorem r4s2_unitConj_mul {N m_ref : ℕ}
    (A B : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj (A * B) σ = r4_unitConj A (r4_unitConj B σ) := by
  simp only [r4_unitConj]
  have hk : ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (A * B)) =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ A) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem r4s2_unitConj_smul {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ) (c : ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj U (c • σ) = c • r4_unitConj U σ := by
  dsimp only [r4_unitConj]
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem r4s2_unitConj_add {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj U (σ₁ + σ₂) = r4_unitConj U σ₁ + r4_unitConj U σ₂ := by
  dsimp only [r4_unitConj]
  rw [Matrix.mul_add, Matrix.add_mul]

theorem r4s2_unitConj_posSemidef {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : σ.PosSemidef) :
    (r4_unitConj U σ).PosSemidef :=
  hσ.mul_mul_conjTranspose_same _

theorem r4s2_unitConj_isDensityOperator {N m_ref : ℕ}
    {U : Matrix (Qubits N) (Qubits N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Qubits N) ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r4_unitConj U σ) := by
  refine r4s1_isDensityOperator_conj_unitary hσ ?_
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change U * Uᴴ = 1 at hU
  change ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, hU, Matrix.one_kronecker_one]

private theorem r4s2_embedOp_swapBit_eq {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (b : Bool) (y x : Qubits N) :
    embedOp M w y x = embedOp M w (r4_setWire q b y) (r4s2_swapBit q (y q) b x) := by
  have hcomp_y : (r4_setWire q b y) ∘ w = y ∘ w := by
    funext i
    dsimp only [Function.comp_apply]
    exact r4s2_setWire_of_ne (fun h => hq ⟨i, h⟩) b y
  by_cases hxy : x q = y q
  · have hswap : r4s2_swapBit q (y q) b x = r4_setWire q b x := by
      simp [r4s2_swapBit, hxy]
    have hcomp_x : (r4_setWire q b x) ∘ w = x ∘ w := by
      funext i
      dsimp only [Function.comp_apply]
      exact r4s2_setWire_of_ne (fun h => hq ⟨i, h⟩) b x
    rw [hswap]
    simp only [embedOp, Matrix.of_apply, hcomp_y, hcomp_x]
    congr 1
    apply propext
    constructor
    · intro h a ha
      by_cases haq : a = q
      · subst haq; simp [r4s2_setWire_self]
      · simp [r4s2_setWire_of_ne haq, h a ha]
    · intro h a ha
      by_cases haq : a = q
      · subst haq; exact hxy.symm
      · have := h a ha
        simpa [r4s2_setWire_of_ne haq] using this
  · have h1 : embedOp M w y x = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg (fun h => hxy (h q hq).symm)]
    have h2 : embedOp M w (r4_setWire q b y) (r4s2_swapBit q (y q) b x) = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      have hq' := h q hq
      rw [r4s2_setWire_self] at hq'
      have hx' : r4s2_swapBit q (y q) b x q = b := hq'.symm
      rw [r4s2_swapBit_apply_eq_iff] at hx'
      exact hxy hx'
    rw [h1, h2]

theorem r4s2_traceAndSetWire_unitConj_embedOp {k N m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj (embedOp M w) (r4_traceAndSetWire q v σ) =
      r4_traceAndSetWire q v (r4_unitConj (embedOp M w) σ) := by
  ext p₁ p₂
  rcases p₁ with ⟨r₁, y₁⟩
  rcases p₂ with ⟨r₂, y₂⟩
  rw [r4s2_unitConj_apply]
  simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_unitConj_apply]
  have hleft : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp M w y₁ x₁ *
        ((∑ b : Bool, σ (r₁, r4_setWire q b x₁) (r₂, r4_setWire q b x₂)) *
          v (x₁ q) * star (v (x₂ q))) *
        star (embedOp M w y₂ x₂)) =
      (∑ b : Bool, ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        embedOp M w y₁ x₁ * σ (r₁, r4_setWire q b x₁) (r₂, r4_setWire q b x₂) *
          star (embedOp M w y₂ x₂)) *
        v (y₁ q) * star (v (y₂ q)) := by
    have hterm : ∀ x₁ x₂ : Qubits N,
        embedOp M w y₁ x₁ *
          ((∑ b : Bool, σ (r₁, r4_setWire q b x₁) (r₂, r4_setWire q b x₂)) *
            v (x₁ q) * star (v (x₂ q))) *
          star (embedOp M w y₂ x₂) =
        ∑ b : Bool,
          (embedOp M w y₁ x₁ * σ (r₁, r4_setWire q b x₁) (r₂, r4_setWire q b x₂) *
            star (embedOp M w y₂ x₂)) *
            v (y₁ q) * star (v (y₂ q)) := by
      intro x₁ x₂
      by_cases hx₁ : x₁ q = y₁ q
      · by_cases hx₂ : x₂ q = y₂ q
        · rw [hx₁, hx₂]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        · have h0 : embedOp M w y₂ x₂ = 0 := by
            simp only [embedOp, Matrix.of_apply]
            exact if_neg (fun h => hx₂ (h q hq).symm)
          simp [h0]
      · have h0 : embedOp M w y₁ x₁ = 0 := by
          simp only [embedOp, Matrix.of_apply]
          exact if_neg (fun h => hx₁ (h q hq).symm)
        simp [h0]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
  rw [hleft]
  congr 2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have reindex : ∀ (f : Qubits N → Qubits N → ℂ),
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f x₁ x₂) =
        ∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f (r4s2_swapBit q (y₁ q) b x₁) (r4s2_swapBit q (y₂ q) b x₂) := by
    intro f
    refine Fintype.sum_equiv
      ⟨r4s2_swapBit q (y₁ q) b, r4s2_swapBit q (y₁ q) b, r4s2_swapBit_invol q (y₁ q) b, r4s2_swapBit_invol q (y₁ q) b⟩
      _ _ (fun x₁ => ?_)
    refine Fintype.sum_equiv
      ⟨r4s2_swapBit q (y₂ q) b, r4s2_swapBit q (y₂ q) b, r4s2_swapBit_invol q (y₂ q) b, r4s2_swapBit_invol q (y₂ q) b⟩
      _ _ (fun x₂ => ?_)
    dsimp only [Equiv.coe_fn_mk]
    rw [r4s2_swapBit_invol, r4s2_swapBit_invol]
  rw [reindex (fun x₁ x₂ =>
    embedOp M w (r4_setWire q b y₁) x₁ * σ (r₁, x₁) (r₂, x₂) *
      star (embedOp M w (r4_setWire q b y₂) x₂))]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  rw [← r4s2_embedOp_swapBit_eq M w hq b y₁ x₁, ← r4s2_embedOp_swapBit_eq M w hq b y₂ x₂]
  by_cases hx₁ : x₁ q = y₁ q
  · by_cases hx₂ : x₂ q = y₂ q
    · have hs₁ : r4_setWire q b x₁ = r4s2_swapBit q (y₁ q) b x₁ := by simp [r4s2_swapBit, hx₁]
      have hs₂ : r4_setWire q b x₂ = r4s2_swapBit q (y₂ q) b x₂ := by simp [r4s2_swapBit, hx₂]
      rw [hs₁, hs₂]
    · have h0 : embedOp M w y₂ x₂ = 0 := by
        simp only [embedOp, Matrix.of_apply]
        exact if_neg (fun h => hx₂ (h q hq).symm)
      simp [h0]
  · have h0 : embedOp M w y₁ x₁ = 0 := by
      simp only [embedOp, Matrix.of_apply]
      exact if_neg (fun h => hx₁ (h q hq).symm)
    simp [h0]

private theorem r4s2_proj_eq_embedOp {N : ℕ} (q : Fin N) (b : Bool) :
    AdaptiveCircuit.proj q b =
      embedOp (Matrix.diagonal fun a : Qubits 1 => if a 0 = b then 1 else 0)
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) := by
  ext y z
  simp only [AdaptiveCircuit.proj, embedOp, Matrix.diagonal_apply, Matrix.of_apply]
  have hw0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  by_cases hyz : y = z
  · subst hyz
    simp [hw0]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
          z ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
      · exfalso; apply hyz; funext a
        by_cases ha : a = q
        · subst ha; simpa [hw0] using congrFun h2 0
        · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
      · rw [if_neg h2]
    · rw [if_neg h1]

theorem r4s2_traceAndSetWire_unitConj_proj {N m_ref : ℕ} {q' q : Fin N} (hq : q ≠ q')
    (b : Bool) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj (AdaptiveCircuit.proj q' b) (r4_traceAndSetWire q v σ) =
      r4_traceAndSetWire q v (r4_unitConj (AdaptiveCircuit.proj q' b) σ) := by
  rw [r4s2_proj_eq_embedOp]
  apply r4s2_traceAndSetWire_unitConj_embedOp
  rintro ⟨i, hi⟩
  exact hq hi.symm

theorem r4s2_partialTraceAnc_traceAndSetWire {n a m_ref : ℕ} (u : Fin a) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (r4_traceAndSetWire (Fin.natAdd n u) v σ) = r4_partialTraceAnc σ := by
  ext p₁ p₂
  simp only [r4_partialTraceAnc, r4_traceAndSetWire, Matrix.of_apply]
  have happend_set : ∀ (p : Qubits n) (j : Qubits a) (b : Bool),
      r4_setWire (Fin.natAdd n u) b (Fin.append p j) = Fin.append p (r4_setWire u b j) := by
    intro p j b
    funext k
    rcases lt_or_ge k.val n with hlt | hge
    · let i : Fin n := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd a i := Fin.ext rfl
      have hne : k ≠ Fin.natAdd n u := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [r4s2_setWire_of_ne hne, hk, Fin.append_left, Fin.append_left]
    · have hk : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := by
        ext; simp; omega
      rw [hk]
      by_cases hju : (⟨k.val - n, by omega⟩ : Fin a) = u
      · rw [hju, r4s2_setWire_self, Fin.append_right, r4s2_setWire_self]
      · have hne : Fin.natAdd n ⟨k.val - n, by omega⟩ ≠ Fin.natAdd n u :=
          fun h => hju (Fin.natAdd_injective a n h)
        rw [r4s2_setWire_of_ne hne, Fin.append_right, Fin.append_right, r4s2_setWire_of_ne hju]
  have happend_at : ∀ (p : Qubits n) (j : Qubits a),
      Fin.append p j (Fin.natAdd n u) = j u := fun p j => Fin.append_right p j u
  simp_rw [happend_set, happend_at]
  let G : Qubits a → ℂ := fun j => σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)
  change (∑ j : Qubits a, (∑ b : Bool, G (r4_setWire u b j)) * v (j u) * star (v (j u))) =
    ∑ j : Qubits a, G j
  have hsplit : ∀ b : Bool,
      (∑ j : Qubits a, G (r4_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
    intro b
    have hsplit_c : (∑ j : Qubits a, G (r4_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ c : Bool, (v c * star (v c)) *
          (∑ j : Qubits a, if j u = c then G (r4_setWire u b j) else 0) := by
      have h1 : ∀ j : Qubits a,
          G (r4_setWire u b j) * (v (j u) * star (v (j u))) =
            ∑ c : Bool, (v c * star (v c)) * (if j u = c then G (r4_setWire u b j) else 0) := by
        intro j
        rw [Fintype.sum_bool]
        cases hj : j u <;> simp [mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
    rw [hsplit_c]
    have hconst : ∀ c : Bool,
        (∑ j : Qubits a, if j u = c then G (r4_setWire u b j) else 0) =
          ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
      intro c
      rw [Fintype.sum_equiv
        ⟨r4s2_swapBit u c b, r4s2_swapBit u c b, r4s2_swapBit_invol u c b, r4s2_swapBit_invol u c b⟩
        _ (fun j' => if j' u = b then G j' else 0)]
      intro j
      dsimp only [Equiv.coe_fn_mk]
      by_cases hj : j u = c
      · have hj' : r4s2_swapBit u c b j u = b := (r4s2_swapBit_apply_eq_iff u c b j).2 hj
        have hset : r4_setWire u b j = r4s2_swapBit u c b j := by simp [r4s2_swapBit, hj]
        simp [hj, hj', hset]
      · have hj' : r4s2_swapBit u c b j u ≠ b := fun h => hj ((r4s2_swapBit_apply_eq_iff u c b j).1 h)
        simp [hj, hj']
    simp_rw [hconst, ← Finset.sum_mul, r4s2_sum_bool_mul_star hv, one_mul]
  calc
    (∑ j : Qubits a, (∑ b : Bool, G (r4_setWire u b j)) * v (j u) * star (v (j u)))
      = ∑ b : Bool, ∑ j : Qubits a, G (r4_setWire u b j) * (v (j u) * star (v (j u))) := by
          simp_rw [mul_assoc, Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ b : Bool, ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
          refine Finset.sum_congr rfl (fun b _ => hsplit b)
    _ = ∑ j' : Qubits a, ∑ b : Bool, if j' u = b then G j' else 0 := Finset.sum_comm
    _ = ∑ j' : Qubits a, G j' := by
          refine Finset.sum_congr rfl (fun j' _ => by
            rw [Fintype.sum_bool]
            cases j' u <;> simp)

private def r4s2_wireResetKraus {N : ℕ} (q : Fin N) (v : Bool → ℂ) (b : Bool) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun y z => if z = r4_setWire q b y then v (y q) else 0

private theorem r4s2_wireResetKraus_action {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    r4_unitConj (r4s2_wireResetKraus q v false) σ +
      r4_unitConj (r4s2_wireResetKraus q v true) σ =
    r4_traceAndSetWire q v σ := by
  have hterm : ∀ b : Bool, ∀ p₁ p₂ : Fin m_ref × Qubits N,
      r4_unitConj (r4s2_wireResetKraus q v b) σ p₁ p₂ =
        σ (p₁.1, r4_setWire q b p₁.2) (p₂.1, r4_setWire q b p₂.2) *
          v (p₁.2 q) * star (v (p₂.2 q)) := by
    intro b ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [r4_unitConj, r4s2_wireResetKraus, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₂
      (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (r4_setWire q b y₂)
      (fun u₁ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single i₁
      (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (r4_setWire q b y₁)
      (fun u₂ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    ring
  ext p₁ p₂
  simp only [Matrix.add_apply, r4_traceAndSetWire, Matrix.of_apply, Fintype.sum_bool,
    hterm false p₁ p₂, hterm true p₁ p₂]
  ring

private theorem r4s2_wireResetKraus_sum_one {N : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (r4s2_wireResetKraus q v false)ᴴ * r4s2_wireResetKraus q v false +
      (r4s2_wireResetKraus q v true)ᴴ * r4s2_wireResetKraus q v true = 1 := by
  have hnorm : star (v false) * v false + star (v true) * v true = 1 := by
    have hmul : ∀ b : Bool, star (v b) * v b = ((‖v b‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul false, hmul true, ← Complex.ofReal_add, hv, Complex.ofReal_one]
  ext z₁ z₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    r4s2_wireResetKraus, Matrix.of_apply, Matrix.one_apply]
  by_cases hzz : z₁ = z₂
  · subst hzz
    simp only [↓reduceIte]
    have hsplit : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = r4_setWire q b y then v (y q) else 0) *
            (if z₁ = r4_setWire q b y then v (y q) else 0)) =
        if z₁ q = b then
          (∑ y : Qubits N,
            if y = r4_setWire q false z₁ ∨ y = r4_setWire q true z₁ then
              star (v (y q)) * v (y q) else 0)
        else 0 := by
      intro b
      by_cases hzb : z₁ q = b
      · rw [if_pos hzb]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : z₁ = r4_setWire q b y ↔
            (y = r4_setWire q false z₁ ∨ y = r4_setWire q true z₁) := by
          constructor
          · intro h
            subst h
            cases hyq : y q
            · left
              funext a
              by_cases ha : a = q
              · subst ha; simp [r4_setWire, hyq]
              · simp [r4_setWire, Function.update_of_ne ha]
            · right
              funext a
              by_cases ha : a = q
              · subst ha; simp [r4_setWire, hyq]
              · simp [r4_setWire, Function.update_of_ne ha]
          · rintro (rfl | rfl)
            · funext a
              by_cases ha : a = q
              · subst ha; simp [r4_setWire, hzb]
              · simp [r4_setWire, Function.update_of_ne ha]
            · funext a
              by_cases ha : a = q
              · subst ha; simp [r4_setWire, hzb]
              · simp [r4_setWire, Function.update_of_ne ha]
        by_cases hy : z₁ = r4_setWire q b y
        · rw [if_pos hy, if_pos (hiff.mp hy)]
        · rw [if_neg hy, if_neg (mt hiff.mpr hy), star_zero, mul_zero]
      · rw [if_neg hzb]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : z₁ ≠ r4_setWire q b y := by
          intro h
          apply hzb
          have := congrFun h q
          simpa [r4_setWire] using this
        simp [hne]
    rw [hsplit false, hsplit true]
    have hdisj : r4_setWire q false z₁ ≠ r4_setWire q true z₁ := by
      intro h
      have := congrFun h q
      simp [r4_setWire] at this
    have hpair :
        (∑ y : Qubits N,
          if y = r4_setWire q false z₁ ∨ y = r4_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) = 1 := by
      have hsep : ∀ y : Qubits N,
          (if y = r4_setWire q false z₁ ∨ y = r4_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) =
          (if y = r4_setWire q false z₁ then star (v (y q)) * v (y q) else 0) +
          (if y = r4_setWire q true z₁ then star (v (y q)) * v (y q) else 0) := by
        intro y
        by_cases h1 : y = r4_setWire q false z₁
        · subst h1; simp [hdisj]
        · by_cases h2 : y = r4_setWire q true z₁
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsep, Finset.sum_add_distrib]
      have hterm : ∀ b : Bool,
          (∑ y : Qubits N,
            if y = r4_setWire q b z₁ then star (v (y q)) * v (y q) else 0) =
          star (v b) * v b := by
        intro b
        rw [Finset.sum_eq_single (r4_setWire q b z₁)
          (fun y _ hy => if_neg hy) (fun h => False.elim (h (Finset.mem_univ _)))]
        simp [r4_setWire]
      rw [hterm false, hterm true]
      exact hnorm
    rw [hpair]
    cases z₁ q <;> simp
  · simp only [hzz, ↓reduceIte]
    have hzero : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = r4_setWire q b y then v (y q) else 0) *
            (if z₂ = r4_setWire q b y then v (y q) else 0)) = 0 := by
      intro b
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : z₁ = r4_setWire q b y
      · have h2 : z₂ ≠ r4_setWire q b y := fun h2 => hzz (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    rw [hzero false, hzero true, add_zero]

theorem r4s2_traceAndSetWire_posSemidef {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : σ.PosSemidef) :
    (r4_traceAndSetWire q v σ).PosSemidef := by
  rw [← r4s2_wireResetKraus_action q v σ]
  exact (hσ.mul_mul_conjTranspose_same _).add (hσ.mul_mul_conjTranspose_same _)

theorem r4s2_traceAndSetWire_trace {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r4_traceAndSetWire q v σ).trace = σ.trace := by
  rw [← r4s2_wireResetKraus_action q v σ]
  have htr_conj : ∀ K : Matrix (Qubits N) (Qubits N) ℂ,
      (r4_unitConj K σ).trace =
        (σ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K))).trace := by
    intro K
    dsimp only [r4_unitConj]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  rw [Matrix.trace_add, htr_conj, htr_conj, ← Matrix.trace_add, ← Matrix.mul_add]
  have h1 :
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s2_wireResetKraus q v false)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s2_wireResetKraus q v false) +
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s2_wireResetKraus q v true)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ r4s2_wireResetKraus q v true) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
      ← Matrix.kronecker_add, r4s2_wireResetKraus_sum_one q v hv, Matrix.one_kronecker_one]
  rw [h1, Matrix.mul_one]

theorem r4s2_traceAndSetWire_isDensityOperator {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (r4_traceAndSetWire q v σ) :=
  ⟨r4s2_traceAndSetWire_posSemidef q v hσ.1, (r4s2_traceAndSetWire_trace q v hv σ).trans hσ.2⟩

/-! ### `channelRef` stepping lemmas -/

private theorem r4s2_list_sum_map_smul {α M : Type*} [AddCommMonoid M]
    [Module ℂ M] (l : List α) (c : ℂ) (f : α → M) :
    (l.map fun x => c • f x).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]

theorem r4s2_channelRef_smul {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (c : ℂ) (A : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m (c • A) = c • B.channelRef m A := by
  dsimp only [AdaptiveCircuit.channelRef]
  rw [← r4s2_list_sum_map_smul]
  congr 1
  refine List.map_congr_left (fun K _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem r4s2_channelRef_gate {S : Set Gate} {n : ℕ}
    (g : GateApp S n) (k : AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.gate g k).channelRef m ρ =
      k.channelRef m (r4_unitConj (embedOp g.gate.mat g.wires) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, r4_unitConj]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun K _ => ?_)
  dsimp only [Function.comp_apply]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * embedOp g.gate.mat g.wires) =
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ embedOp g.gate.mat g.wires) := by
    rw [← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem r4s2_channelRef_measure {S : Set Gate} {n : ℕ}
    (q : Fin n) (k : Bool → AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.measure q k).channelRef m ρ =
      (k false).channelRef m (r4_unitConj (AdaptiveCircuit.proj q false) ρ) +
      (k true).channelRef m (r4_unitConj (AdaptiveCircuit.proj q true) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, r4_unitConj]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q false) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q true) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem r4s2_channelRef_prependCircuit {S : Set Gate} {n : ℕ}
    (c : Circuit S n) (B : AdaptiveCircuit S n) (m : ℕ)
    (σ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (r4_prependCircuit c B).channelRef m σ = B.channelRef m (r4_unitConj c.unitary σ) := by
  induction c generalizing σ with
  | nil => rw [r4_prependCircuit, List.foldr_nil, r4s1_unitary_nil, r4s2_unitConj_one]
  | cons g gs ih =>
      dsimp only [r4_prependCircuit]
      rw [List.foldr_cons]
      change (AdaptiveCircuit.gate g (r4_prependCircuit gs B)).channelRef m σ = _
      rw [r4s2_channelRef_gate, ih, r4s1_unitary_cons, r4s2_unitConj_mul]

theorem r4s2_channelRef_congr_krausList {S₁ S₂ : Set Gate} {n : ℕ}
    (A₁ : AdaptiveCircuit S₁ n) (A₂ : AdaptiveCircuit S₂ n)
    (hk : A₁.krausList = A₂.krausList) (m : ℕ)
    (σ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    A₁.channelRef m σ = A₂.channelRef m σ := by
  dsimp only [AdaptiveCircuit.channelRef]
  rw [hk]

/-! ### `rot`, `r4_rotOnWire`, `CliffordTS` gates, and T-gate distinction -/

theorem r4s2_submatrix1_one :
    ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : y 0 = z 0
  · have hyz : y = z := by funext i; fin_cases i; exact h
    simp [hyz]
  · have hyz : y ≠ z := fun heq => h (congrFun heq 0)
    simp [h, hyz]

theorem r4s2_submatrix1_mul (A B : Matrix Bool Bool ℂ) :
    ((A * B).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
      (A.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
        (B.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [Equiv.funUnique]

theorem r4s2_rot_zero : rot 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]

theorem r4s2_rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  ext a b
  cases a <;> cases b <;> simp [rot, Matrix.mul_apply]
  rw [add_mul, Complex.exp_add]

theorem r4s2_rotOnWire_zero {N : ℕ} (q : Fin N) : r4_rotOnWire 0 q = 1 := by
  unfold r4_rotOnWire
  rw [r4s2_rot_zero]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [r4s2_submatrix1_one, embedOp_one]

theorem r4s2_rotOnWire_add {N : ℕ} (α β : ℝ) (q : Fin N) :
    r4_rotOnWire (α + β) q = r4_rotOnWire α q * r4_rotOnWire β q := by
  unfold r4_rotOnWire
  rw [r4s2_rot_add]
  change embedOp (((rot α * rot β).submatrix (fun b : Qubits 1 => b 0)
      (fun b : Qubits 1 => b 0))) _ =
    embedOp ((rot α).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _ *
      embedOp ((rot β).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _
  rw [r4s2_submatrix1_mul, r4s1_embedOp_mul]

theorem r4s2_hadamard_mem_cliffordTS : Gate.ofMatrix1 hadamard ∈ CliffordTS :=
  Or.inl (by simp [CliffordT])

theorem r4s2_cnot_mem_cliffordTS : Gate.ofMatrix2 cnot ∈ CliffordTS :=
  Or.inl (by simp [CliffordT])

theorem r4s2_sGate_mem_cliffordTS : sGate ∈ CliffordTS :=
  Or.inr rfl

theorem r4s2_tGate_mem_cliffordTS : tGate ∈ CliffordTS :=
  Or.inl (by simp [CliffordT, tGate])

theorem r4s2_hadamard_ne_tGate : Gate.ofMatrix1 hadamard ≠ tGate := by
  intro h
  have hm := congrArg (fun g => g.mat (fun _ => false) (fun _ => true)) h
  simp only [Gate.ofMatrix1, tGate, Matrix.submatrix_apply, hadamard, gateT,
    Matrix.of_apply, Matrix.diagonal_apply] at hm
  norm_num at hm

theorem r4s2_cnot_ne_tGate : Gate.ofMatrix2 cnot ≠ tGate := by
  intro h
  have ha := congrArg Gate.arity h
  simp [Gate.ofMatrix2, tGate, Gate.ofMatrix1] at ha

theorem r4s2_sGate_ne_tGate : sGate ≠ tGate := by
  intro h
  have hm := congrArg (fun g => (g.mat (fun _ => true) (fun _ => true)).re) h
  simp only [sGate, tGate, Gate.ofMatrix1, Matrix.submatrix_apply, rot, gateT,
    Matrix.diagonal_apply, ↓reduceIte] at hm
  have hs : (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).re = 0 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two]
  have ht : (Complex.exp (Complex.I * Real.pi / 4)).re = Real.sqrt 2 / 2 := by
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_four]
  rw [hs, ht] at hm
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

theorem r4s2_rot_pi_div_four_eq_gateT : rot (Real.pi / 2 ^ 2) = gateT := by
  ext a b
  cases a <;> cases b <;> simp [rot, gateT]
  congr 1; ring

theorem r4s2_rot_pi_div_two_eq_sGate : Gate.ofMatrix1 (rot (Real.pi / 2 ^ 1)) = sGate := by
  simp [sGate]

theorem r4s2_rot_pi_div_two_sq : rot (Real.pi / 2) * rot (Real.pi / 2) = pauliZ := by
  rw [← r4s2_rot_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  ext a b
  cases a <;> cases b <;> simp [rot, pauliZ, Complex.exp_pi_mul_I]

private theorem r4s2_hadamard_pauliZ_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> field_simp <;> simp [h2]

/-! ### `CliffordTS` reset circuits, `X` gate, and `stateInjection_step` -/

private theorem r4s2_embedOp_submatrix1 {n : ℕ} (M : Matrix Bool Bool ℂ)
    (w : Fin 1 ↪ Fin n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) w =
      Matrix.of fun y z : Qubits n =>
        if ∀ a : Fin n, a ≠ w 0 → y a = z a then M (y (w 0)) (z (w 0)) else 0 := by
  ext y z
  have hr : ∀ a : Fin n, (a ∉ Set.range w) ↔ a ≠ w 0 := by
    intro a
    constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · rintro h ⟨i, hi⟩; fin_cases i; exact h hi.symm
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  rw [if_congr (forall_congr' fun a => imp_congr_left (hr a)) rfl rfl]

private theorem r4s2_gateApp1_unitary_eq {S : Set Gate} (M : Matrix Bool Bool ℂ)
    (hm : Gate.ofMatrix1 M ∈ S) :
    embedOp (app1 M hm (0 : Fin 1)).gate.mat (app1 M hm (0 : Fin 1)).wires =
      M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
  change embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) = _
  ext y z
  have hrange : ∀ a : Fin 1, a ∈ Set.range
      (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) :=
    fun a => ⟨0, Fin.ext (by simp)⟩
  dsimp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos (fun a ha => absurd (hrange a) ha)]
  rfl

noncomputable def r4s2_xCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r4s2_hadamard_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS 0,
   app1 hadamard r4s2_hadamard_mem_cliffordTS 0]

theorem r4s2_xCirc_size : r4s2_xCirc.size = 4 := by
  simp [r4s2_xCirc, Circuit.size]

theorem r4s2_xCirc_no_tGate : ∀ g ∈ r4s2_xCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r4s2_xCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact r4s2_hadamard_ne_tGate
  · exact r4s2_sGate_ne_tGate
  · exact r4s2_sGate_ne_tGate
  · exact r4s2_hadamard_ne_tGate

private theorem r4s2_xCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r4s2_xCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0 := by
  have hu : r4s2_xCirc.unitary =
      pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r4s2_xCirc, r4s1_unitary_cons, r4s1_unitary_cons, r4s1_unitary_cons, r4s1_unitary_cons,
      r4s1_unitary_nil, one_mul]
    rw [r4s2_gateApp1_unitary_eq hadamard r4s2_hadamard_mem_cliffordTS,
      r4s2_gateApp1_unitary_eq (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS]
    rw [← r4s2_submatrix1_mul, ← r4s2_submatrix1_mul, ← r4s2_submatrix1_mul]
    rw [Matrix.mul_assoc hadamard (rot (Real.pi / 2)) (rot (Real.pi / 2)),
      r4s2_rot_pi_div_two_sq, r4s2_hadamard_pauliZ_hadamard]
  rw [hu, r4s2_embedOp_submatrix1]
  rfl

noncomputable def r4s2_resetWireCirc {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) : AdaptiveCircuit CliffordTS N :=
  .measure q (fun b =>
    match b with
    | false => cont
    | true =>
        r4_prependCircuit
          (r4_liftCircuit (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
            r4s2_xCirc)
          cont)

theorem r4s2_resetWireCirc_maxGates {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) :
    (r4s2_resetWireCirc q cont).maxGates = 4 + cont.maxGates := by
  dsimp [r4s2_resetWireCirc, AdaptiveCircuit.maxGates]
  rw [r4_prependCircuit_maxGates, r4_liftCircuit_size, r4s2_xCirc_size]
  omega

theorem r4s2_resetWireCirc_maxCountIn_tGate {N : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N) :
    (r4s2_resetWireCirc q cont).maxCountIn {tGate} = cont.maxCountIn {tGate} := by
  dsimp [r4s2_resetWireCirc, AdaptiveCircuit.maxCountIn]
  rw [r4_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
    simp only [r4_liftCircuit, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact r4s2_xCirc_no_tGate g₀ hg₀)]
  simp

theorem r4s2_resetWireCirc_channelRef {N m_ref : ℕ} (q : Fin N)
    (cont : AdaptiveCircuit CliffordTS N)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r4s2_resetWireCirc q cont).channelRef m_ref σ =
      cont.channelRef m_ref (r4_traceAndSetWire q (basisVec false) σ) := by
  dsimp only [r4s2_resetWireCirc]
  rw [r4s2_channelRef_measure, r4s2_channelRef_prependCircuit, r4s1_liftCircuit_unitary,
    ← r4s2_unitConj_mul]
  change cont.channelRef m_ref (r4_unitConj (AdaptiveCircuit.proj q false) σ) +
      cont.channelRef m_ref
        (r4_unitConj
          (embedOp r4s2_xCirc.unitary ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ *
            AdaptiveCircuit.proj q true) σ) = _
  rw [← r4s1_channelRef_add]
  congr 1
  rw [r4s2_xCirc_unitary_embed]
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [Matrix.add_apply, r4s2_unitConj_apply, r4s2_unitConj_apply]
  simp only [r4_traceAndSetWire, Matrix.of_apply]
  have htermF :
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        AdaptiveCircuit.proj q false y₁ x₁ * σ (r₁, x₁) (r₂, x₂) *
          star (AdaptiveCircuit.proj q false y₂ x₂)) =
      if y₁ q = false ∧ y₂ q = false then
        σ (r₁, r4_setWire q false y₁) (r₂, r4_setWire q false y₂)
      else 0 := by
    have hp : ∀ y x : Qubits N, AdaptiveCircuit.proj q false y x =
        if y = x ∧ y q = false then 1 else 0 := by
      intro y x
      simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply]
      by_cases h : y = x
      · subst h; simp
      · simp [h]
    simp_rw [hp]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [hx₂.symm])]
    have h12 : ∀ (y : Qubits N), y q = false → r4_setWire q false y = y := fun y hy => by
      funext a; by_cases ha : a = q <;> simp [r4_setWire, ha, hy]
    by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false
    · simp only [↓reduceIte, h1, h2, and_self, h12 _ h1, h12 _ h2, one_mul, mul_one, star_one]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hmulX : ∀ y x : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
        AdaptiveCircuit.proj q true) y x =
      if y q = false ∧ x = r4_setWire q true y then 1 else 0 := by
    intro y x
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single x (fun z hz => by simp [hz])]
    by_cases hy : y q = false
    · by_cases hx : x = r4_setWire q true y
      · subst hx
        have hq1 : r4_setWire q true y q = true := r4s2_setWire_self q true y
        have ha : ∀ a : Fin N, a ≠ q → y a = r4_setWire q true y a := fun a ha =>
          (r4s2_setWire_of_ne ha true y).symm
        rw [if_pos ha, if_pos rfl, if_pos hq1, mul_one, hy, hq1]
        simp [pauliX]
      · have hnot : ¬ ((∀ a : Fin N, a ≠ q → y a = x a) ∧ x q = true) := by
          rintro ⟨ha, hxq⟩
          apply hx; funext a
          by_cases haq : a = q
          · subst haq; rw [r4s2_setWire_self, hxq]
          · rw [r4s2_setWire_of_ne haq]; exact (ha a haq).symm
        by_cases hxq : x q = true
        · rw [if_pos rfl, if_pos hxq, mul_one]
          by_cases h1 : ∀ a : Fin N, a ≠ q → y a = x a
          · exact False.elim (hnot ⟨h1, hxq⟩)
          · rw [if_neg h1, if_neg (fun h => hx h.2)]
        · simp [hxq, hy, hx]
    · by_cases hxq : x q = true
      · simp [hy, hxq, pauliX]
      · simp [hy, hxq]
  have htermT :
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        ((Matrix.of fun y z : Qubits N =>
            if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
          AdaptiveCircuit.proj q true) y₁ x₁ *
          σ (r₁, x₁) (r₂, x₂) *
          star (((Matrix.of fun y z : Qubits N =>
            if ∀ a : Fin N, a ≠ q → y a = z a then pauliX (y q) (z q) else 0) *
            AdaptiveCircuit.proj q true) y₂ x₂)) =
      if y₁ q = false ∧ y₂ q = false then
        σ (r₁, r4_setWire q true y₁) (r₂, r4_setWire q true y₂)
      else 0 := by
    simp_rw [hmulX]
    rw [Fintype.sum_eq_single (r4_setWire q true y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (r4_setWire q true y₂) (fun x₂ hx₂ => by simp [hx₂])]
    by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false <;> simp [h1, h2]
  rw [htermF, htermT]
  by_cases h1 : y₁ q = false <;> by_cases h2 : y₂ q = false <;>
    simp [h1, h2, basisVec, add_comm]

noncomputable def r4s2_resetFalseCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r4s2_hadamard_mem_cliffordTS 0]

noncomputable def r4s2_resetTrueCirc : Circuit CliffordTS 1 :=
  [app1 hadamard r4s2_hadamard_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS 0,
   app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS 0]

theorem r4s2_resetFalseCirc_size : r4s2_resetFalseCirc.size = 1 := by
  simp [r4s2_resetFalseCirc, Circuit.size]

theorem r4s2_resetTrueCirc_size : r4s2_resetTrueCirc.size = 3 := by
  simp [r4s2_resetTrueCirc, Circuit.size]

theorem r4s2_resetFalseCirc_no_tGate :
    ∀ g ∈ r4s2_resetFalseCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r4s2_resetFalseCirc, List.mem_singleton] at hg
  subst hg
  exact r4s2_hadamard_ne_tGate

theorem r4s2_resetTrueCirc_no_tGate :
    ∀ g ∈ r4s2_resetTrueCirc, g.gate ∉ ({tGate} : Set Gate) := by
  intro g hg
  simp only [r4s2_resetTrueCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact r4s2_hadamard_ne_tGate
  · exact r4s2_sGate_ne_tGate
  · exact r4s2_sGate_ne_tGate

private theorem r4s2_resetFalseCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r4s2_resetFalseCirc.unitary
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then hadamard (y q) (z q) else 0 := by
  have hu : r4s2_resetFalseCirc.unitary =
      hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r4s2_resetFalseCirc, r4s1_unitary_cons, r4s1_unitary_nil, one_mul]
    exact r4s2_gateApp1_unitary_eq hadamard r4s2_hadamard_mem_cliffordTS
  rw [hu, r4s2_embedOp_submatrix1]
  rfl

private theorem r4s2_resetTrueCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp r4s2_resetTrueCirc.unitary
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then (pauliZ * hadamard) (y q) (z q) else 0 := by
  have hu : r4s2_resetTrueCirc.unitary =
      (pauliZ * hadamard).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [r4s2_resetTrueCirc, r4s1_unitary_cons, r4s1_unitary_cons, r4s1_unitary_cons,
      r4s1_unitary_nil, one_mul]
    rw [r4s2_gateApp1_unitary_eq hadamard r4s2_hadamard_mem_cliffordTS,
      r4s2_gateApp1_unitary_eq (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS]
    rw [← r4s2_submatrix1_mul, ← r4s2_submatrix1_mul, r4s2_rot_pi_div_two_sq]
  rw [hu, r4s2_embedOp_submatrix1]
  rfl

private def r4s2_cnotFun {n : ℕ} (a t : Fin n) (x : Qubits n) : Qubits n :=
  fun k => if k = t then xor (x t) (x a) else x k

private theorem r4s2_embedOp_cnotApp_apply {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) (z x : Qubits n) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires z x =
      if z = r4s2_cnotFun a t x then 1 else 0 := by
  change (if ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
    then (if z a = x a ∧ z t = xor (x t) (x a) then (1 : ℂ) else 0) else 0) =
    if z = r4s2_cnotFun a t x then 1 else 0
  have hc : (∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k) ∧
      (z a = x a ∧ z t = xor (x t) (x a)) ↔ z = r4s2_cnotFun a t x := by
    constructor
    · rintro ⟨hk, ha, ht⟩
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [r4s2_cnotFun, ht]
      · by_cases hka : k = a
        · subst hka; simp [r4s2_cnotFun, hat, ha]
        · have hnot : k ∉ Set.range ![a, t] := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkt hi.symm
          simp [r4s2_cnotFun, hkt, hk k hnot]
    · intro hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkt : k ≠ t := fun h => hk ⟨1, by simp [h]⟩
        simp [r4s2_cnotFun, hkt]
      · simp [r4s2_cnotFun, hat]
      · simp [r4s2_cnotFun]
  by_cases h1 : ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
  · rw [if_pos h1]
    by_cases h2 : z a = x a ∧ z t = xor (x t) (x a)
    · rw [if_pos h2, if_pos (hc.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hc.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hc.2 h3).1)]

private theorem r4s2_stateInjection_kraus_apply {N : ℕ} (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank)
    (b : Bool) (M : Matrix Bool Bool ℂ) (y x : Qubits N) :
    ((Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
      AdaptiveCircuit.proj w_bank b *
      embedOp (cnotApp r4s2_cnot_mem_cliffordTS w_targ w_bank hne).gate.mat
        (cnotApp r4s2_cnot_mem_cliffordTS w_targ w_bank hne).wires) y x =
      if x = r4_setWire w_bank (xor b (y w_targ)) y then M (y w_bank) b else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
        AdaptiveCircuit.proj w_bank b) y z =
        if (∀ a : Fin N, a ≠ w_bank → y a = z a) ∧ z w_bank = b then M (y w_bank) b else 0 := by
    intro z
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single z (fun z' hz' => by simp [hz'])]
    by_cases hzw : z w_bank = b
    · simp [hzw]
    · simp [hzw]
  simp_rw [h1, r4s2_embedOp_cnotApp_apply]
  rw [Fintype.sum_eq_single (r4s2_cnotFun w_targ w_bank x) (fun z hz => by simp [hz])]
  simp only [↓reduceIte, mul_one]
  have heq : ((∀ a : Fin N, a ≠ w_bank → y a = r4s2_cnotFun w_targ w_bank x a) ∧
      r4s2_cnotFun w_targ w_bank x w_bank = b) ↔
      x = r4_setWire w_bank (xor b (y w_targ)) y := by
    constructor
    · rintro ⟨ha, hb⟩
      funext a
      by_cases hab : a = w_bank
      · subst hab
        simp only [r4s2_cnotFun, ↓reduceIte] at hb
        have hwt : y w_targ = x w_targ := by simpa [r4s2_cnotFun, hne] using ha w_targ hne
        rw [r4s2_setWire_self, ← hb, hwt]
        cases hx1 : x a <;> cases hx2 : x w_targ <;> simp
      · rw [r4s2_setWire_of_ne hab]
        have := ha a hab
        simpa [r4s2_cnotFun, hab] using this.symm
    · intro hx
      subst hx
      refine ⟨?_, ?_⟩
      · intro a ha
        simp [r4s2_cnotFun, ha, r4s2_setWire_of_ne ha]
      · simp only [r4s2_cnotFun, ↓reduceIte, r4s2_setWire_self, r4s2_setWire_of_ne hne]
        cases b <;> cases y w_targ <;> decide
  by_cases hcond : (∀ a : Fin N, a ≠ w_bank → y a = r4s2_cnotFun w_targ w_bank x a) ∧
      r4s2_cnotFun w_targ w_bank x w_bank = b
  · rw [if_pos hcond, if_pos (heq.1 hcond)]
  · rw [if_neg hcond, if_neg (fun h => hcond (heq.2 h))]

private theorem r4s2_hadamard_col_false (a : Bool) :
    hadamard a false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [hadamard]

private theorem r4s2_pauliZ_hadamard_col_true (a : Bool) :
    (pauliZ * hadamard) a true = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [pauliZ, hadamard, Matrix.mul_apply]

private theorem r4s2_rotOnWire_apply {N : ℕ} (θ : ℝ) (q : Fin N) (y x : Qubits N) :
    r4_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
  change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
  rw [r4s2_embedOp_submatrix1, Matrix.of_apply]
  have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  rw [hq0]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx]
    split_ifs with h1
    · have hq : y q ≠ x q := fun hq => by
        apply hyx; funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      simp [rot, Matrix.diagonal_apply]
      intro h; exact absurd h hq
    · rfl

theorem r4s2_stateInjection_step :
    ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r4_HasPureWire w_bank (resourceVec θ) σ →
      let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
      let g_cnot := cnotApp r4s2_cnot_mem_cliffordTS w_targ w_bank hne
      let σ_cnot := r4_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
      let P (b : Bool) := AdaptiveCircuit.proj w_bank b
      r4_unitConj (embedOp r4s2_resetFalseCirc.unitary w1_bank)
          (r4_unitConj (P false) σ_cnot) =
        ((1 / 2 : ℝ) : ℂ) •
          r4_unitConj (r4_rotOnWire θ w_targ)
            (r4_traceAndSetWire w_bank plusVec σ) ∧
      r4_unitConj (embedOp r4s2_resetTrueCirc.unitary w1_bank)
          (r4_unitConj (P true) σ_cnot) =
        ((1 / 2 : ℝ) : ℂ) •
          r4_unitConj (r4_rotOnWire (-θ) w_targ)
            (r4_traceAndSetWire w_bank plusVec σ) := by
  intro N m_ref w_targ w_bank hne θ σ h_pure
  dsimp only
  rw [← r4s2_unitConj_mul, ← r4s2_unitConj_mul, ← r4s2_unitConj_mul, ← r4s2_unitConj_mul]
  rw [r4s2_resetFalseCirc_unitary_embed, r4s2_resetTrueCirc_unitary_embed]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne0]
    rw [hsq]
    norm_num
  constructor
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [r4s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, r4s2_unitConj_apply]
    simp_rw [r4s2_stateInjection_kraus_apply w_targ w_bank hne false hadamard]
    rw [Fintype.sum_eq_single (r4_setWire w_bank (y₁ w_targ) y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (r4_setWire w_bank (y₂ w_targ) y₂) (fun x₂ hx₂ => by simp [hx₂])]
    simp only [Bool.false_xor, ↓reduceIte, r4s2_hadamard_col_false]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r4s2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r4s2_rotOnWire_apply, hx₂.symm])]
    simp only [r4s2_rotOnWire_apply, ↓reduceIte, r4_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_idem, r4s2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro a
      cases a <;> simp [r4s2_resourceVec_false, r4s2_resourceVec_true, rot]
      ring
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hs := congrArg star (hrv (y₂ w_targ))
      simp only [star_mul'] at hs
      have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [Complex.conj_ofReal]
      rw [hstar_half] at hs
      rw [mul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ _, hs]
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            resourceVec θ (y₁ w_targ) * star (resourceVec θ (y₂ w_targ))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            (resourceVec θ (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ))) := by
              rw [hstar_half]; ring
      _ = (∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot θ (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot θ (y₂ w_targ) (y₂ w_targ))) := by
              rw [← h2_inv, hstar_half]; ring
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [r4s2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, r4s2_unitConj_apply]
    simp_rw [r4s2_stateInjection_kraus_apply w_targ w_bank hne true (pauliZ * hadamard)]
    rw [Fintype.sum_eq_single (r4_setWire w_bank (xor true (y₁ w_targ)) y₁)
      (fun x₁ hx₁ => by simp only [Bool.true_xor] at hx₁ ⊢; simp [hx₁])]
    rw [Fintype.sum_eq_single (r4_setWire w_bank (xor true (y₂ w_targ)) y₂)
      (fun x₂ hx₂ => by simp only [Bool.true_xor] at hx₂ ⊢; simp [hx₂])]
    simp only [↓reduceIte, r4s2_pauliZ_hadamard_col_true]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r4s2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r4s2_rotOnWire_apply, hx₂.symm])]
    simp only [r4s2_rotOnWire_apply, ↓reduceIte, r4_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_idem, r4s2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ (xor true a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      intro a
      cases a <;> simp [r4s2_resourceVec_false, r4s2_resourceVec_true, rot]
      · ring
      · rw [Complex.exp_neg]
        have hne_exp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hne_exp]
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ := congrArg star (hrv (y₂ w_targ))
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    have hexp_star : Complex.exp ((θ : ℂ) * Complex.I) *
        star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      change Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            resourceVec θ (xor true (y₁ w_targ)) * star (resourceVec θ (xor true (y₂ w_targ)))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            (resourceVec θ (xor true (y₁ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (resourceVec θ (xor true (y₂ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              simp only [star_mul', hstar_half]; ring
      _ = (Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I))) *
            (∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₂ w_targ) (y₂ w_targ) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
              simp only [star_mul']
              ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot (-θ) (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, r4_setWire w_bank b y₁) (r₂, r4_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot (-θ) (y₂ w_targ) (y₂ w_targ))) := by
              rw [hexp_star, one_mul, ← h2_inv]
              simp only [star_mul', hstar_half]
              ring

/-! ### `phaseHalving` action on embedded 4-wires -/

private noncomputable def r4s2_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k) :
    Qubits N :=
  fun a => if h : ∃ i : Fin k, w i = a then z (Classical.choose h) else y a

private theorem r4s2_patchWires_apply_w {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k)
    (i : Fin k) : r4s2_patchWires w y z (w i) = z i := by
  have h : ∃ i' : Fin k, w i' = w i := ⟨i, rfl⟩
  simp only [r4s2_patchWires, h, ↓reduceDIte]
  exact congrArg z (w.injective (Classical.choose_spec h))

private theorem r4s2_patchWires_apply_not_mem {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) {a : Fin N} (ha : a ∉ Set.range w) :
    r4s2_patchWires w y z a = y a := by
  have hnot : ¬ ∃ i : Fin k, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
  simp [r4s2_patchWires, hnot]

private theorem r4s2_setWire_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) (i : Fin k) (b : Bool) :
    r4_setWire (w i) b (r4s2_patchWires w y z) = r4s2_patchWires w y (r4_setWire i b z) := by
  funext a
  by_cases ha : a ∈ Set.range w
  · rcases ha with ⟨j, rfl⟩
    by_cases hij : j = i
    · subst hij; simp [r4s2_setWire_self, r4s2_patchWires_apply_w]
    · have hne : w j ≠ w i := fun h => hij (w.injective h)
      simp [r4s2_setWire_of_ne hne, r4s2_patchWires_apply_w, r4s2_setWire_of_ne hij]
  · have hne : a ≠ w i := fun h => ha ⟨i, h.symm⟩
    simp [r4s2_setWire_of_ne hne, r4s2_patchWires_apply_not_mem w y _ ha]

private theorem r4s2_sum_embedOp_mul {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (y : Qubits N) (f : Qubits N → ℂ) :
    (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ z : Qubits k, M (y ∘ w) z * f (r4s2_patchWires w y z) := by
  have hfilt : (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ x ∈ Finset.univ.filter (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        M (y ∘ w) (x ∘ w) * f x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Qubits N => ¬ ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        embedOp M w y x * f x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [embedOp, Matrix.of_apply]
      rw [if_neg hx, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only [embedOp, Matrix.of_apply]
    rw [if_pos hx]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ => x ∘ w)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext a
      by_cases ha : a ∈ Set.range w
      · rcases ha with ⟨i, rfl⟩; exact congrFun h i
      · exact (hx₁ a ha).symm.trans (hx₂ a ha))
    (fun z _ => by
      refine ⟨r4s2_patchWires w y z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        exact (r4s2_patchWires_apply_not_mem w y z ha).symm
      · funext i
        exact r4s2_patchWires_apply_w w y z i)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpx : r4s2_patchWires w y (x ∘ w) = x := by
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact r4s2_patchWires_apply_w w y (x ∘ w) i
        · rw [r4s2_patchWires_apply_not_mem w y _ ha, hx a ha]
      rw [hpx])

private theorem r4s2_vec4_rot_basisVec_apply (θ : ℝ) (b₁ c : Bool) :
    (rot θ).mulVec (basisVec b₁) c = rot θ c c * basisVec b₁ c := by
  cases b₁ <;> cases c <;> simp [rot, basisVec, Matrix.mulVec, dotProduct]

private theorem r4s2_sum_factor_2 {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (S : κ₁ → κ₂ → ℂ) (A : ι₁ → κ₁ → ℂ) (B : ι₂ → κ₂ → ℂ) :
    (∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂)) =
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂) := by
  symm
  calc
    (∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂))
      = ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ x : ι₁, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
          rw [star_sum, Finset.mul_sum]
          have hswap : (∑ i : ι₂, (S k₁ k₂ * ∑ x : ι₁, A x k₁) * star (B i k₂)) =
              ∑ i : ι₂, ∑ x : ι₁, S k₁ k₂ * A x k₁ * star (B i k₂) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hswap, Finset.sum_comm]
    _ = ∑ k₁ : κ₁, ∑ x : ι₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm)
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) :=
          Finset.sum_comm
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ y : ι₂, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm))
    _ = ∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)

theorem r4s2_phaseHalving_on_embed4 (N m_ref : ℕ) (w : Fin 4 ↪ Fin N) (θ : ℝ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (h0 : r4_HasPureWire (w 0) (resourceVec θ) σ)
    (h2 : r4_HasPureWire (w 2) plusVec σ)
    (h3 : r4_HasPureWire (w 3) (basisVec false) σ) :
    r4_unitConj (embedOp (phaseHalving θ).unitary w) σ =
      r4_unitConj (r4_rotOnWire θ (w 1))
        (r4_traceAndSetWire (w 2) (resourceVec θ) σ) := by
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [r4s2_unitConj_apply, r4s2_unitConj_apply]
  let U := (phaseHalving θ).unitary
  have hlhs_z : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, r4s2_patchWires w y₁ z₁) (r₂, r4s2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂) := by
    have hinner : ∀ x₁ : Qubits N,
        (∑ x₂ : Qubits N, embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
        embedOp U w y₁ x₁ *
          star (∑ x₂ : Qubits N, embedOp U w y₂ x₂ * star (σ (r₁, x₁) (r₂, x₂))) := by
      intro x₁
      simp only [star_sum, star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₂ _ => by ring)
    simp_rw [hinner, r4s2_sum_embedOp_mul]
    refine Finset.sum_congr rfl (fun z₁ _ => ?_)
    simp only [star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z₂ _ => by ring)
  rw [hlhs_z]
  let S_σ : Bool → Bool → ℂ := fun b₁ b₁' =>
    ∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      σ (r₁, r4s2_patchWires w y₁ ![b₀, b₁, b₂, b₃])
        (r₂, r4s2_patchWires w y₂ ![b₀, b₁', b₂, b₃])
  have hσ_expand : ∀ (z₁ z₂ : Qubits 4),
      σ (r₁, r4s2_patchWires w y₁ z₁) (r₂, r4s2_patchWires w y₂ z₂) =
        S_σ (z₁ 1) (z₂ 1) *
          (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3)) *
          star (resourceVec θ (z₂ 0) * plusVec (z₂ 2) * basisVec false (z₂ 3)) := by
    intro z₁ z₂
    have step0 := congrFun (congrFun h0 (r₁, r4s2_patchWires w y₁ z₁)) (r₂, r4s2_patchWires w y₂ z₂)
    simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_patchWires,
      r4s2_patchWires_apply_w] at step0
    rw [← step0]
    have step2 : ∀ b₀ : Bool,
        σ (r₁, r4s2_patchWires w y₁ (r4_setWire 0 b₀ z₁))
          (r₂, r4s2_patchWires w y₂ (r4_setWire 0 b₀ z₂)) =
        (∑ b₂ : Bool,
          σ (r₁, r4s2_patchWires w y₁ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₁)))
            (r₂, r4s2_patchWires w y₂ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₂)))) *
          plusVec (z₁ 2) * star (plusVec (z₂ 2)) := by
      intro b₀
      have s := congrFun (congrFun h2 (r₁, r4s2_patchWires w y₁ (r4_setWire 0 b₀ z₁)))
        (r₂, r4s2_patchWires w y₂ (r4_setWire 0 b₀ z₂))
      simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_patchWires,
        r4s2_patchWires_apply_w, r4s2_setWire_of_ne (by decide : (2 : Fin 4) ≠ 0)] at s
      exact s.symm
    have step3 : ∀ b₀ b₂ : Bool,
        σ (r₁, r4s2_patchWires w y₁ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₁)))
          (r₂, r4s2_patchWires w y₂ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₂))) =
        (∑ b₃ : Bool,
          σ (r₁, r4s2_patchWires w y₁ ![b₀, z₁ 1, b₂, b₃])
            (r₂, r4s2_patchWires w y₂ ![b₀, z₂ 1, b₂, b₃])) *
          basisVec false (z₁ 3) * star (basisVec false (z₂ 3)) := by
      intro b₀ b₂
      have s := congrFun (congrFun h3 (r₁, r4s2_patchWires w y₁ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₁))))
        (r₂, r4s2_patchWires w y₂ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z₂)))
      simp only [r4_traceAndSetWire, Matrix.of_apply, r4s2_setWire_patchWires,
        r4s2_patchWires_apply_w, r4s2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 2),
        r4s2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 0)] at s
      have hvec : ∀ (z : Qubits 4) (b₃ : Bool),
          r4_setWire 3 b₃ (r4_setWire 2 b₂ (r4_setWire 0 b₀ z)) = ![b₀, z 1, b₂, b₃] := by
        intro z b₃
        funext i
        fin_cases i <;> simp [r4s2_setWire_self, r4s2_setWire_of_ne]
      simp_rw [hvec] at s
      exact s.symm
    simp_rw [step2, step3]
    dsimp only [S_σ]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ =>
      Finset.sum_congr rfl (fun b₂ _ =>
        Finset.sum_congr rfl (fun b₃ _ => by simp only [star_mul']; ring)))
  have hlhs_expand :
      (∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, r4s2_patchWires w y₁ z₁) (r₂, r4s2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4, ∑ b₁ : Bool, ∑ b₁' : Bool,
        S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
    refine Finset.sum_congr rfl (fun z₁ _ => Finset.sum_congr rfl (fun z₂ _ => ?_))
    rw [hσ_expand z₁ z₂]
    have h1 : ∀ b₁' : Bool,
        (∑ b₁ : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) =
        S_σ (z₁ 1) b₁' *
          (U (y₁ ∘ w) z₁ * (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3))) := by
      intro b₁'
      rw [Fintype.sum_bool]
      cases hz : z₁ 1
      · simp [vec4, basisVec, hz]
      · simp [vec4, basisVec, hz]
    have h2' :
        (∑ b₁ : Bool, ∑ b₁' : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂)) =
        ∑ b₁' : Bool,
          (∑ b₁ : Bool, S_σ b₁ b₁' *
            (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) *
            star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b₁' _ => (Finset.sum_mul _ _ _).symm)
    rw [h2']
    simp_rw [h1]
    rw [Fintype.sum_bool]
    cases hz : z₂ 1
    · simp only [vec4, basisVec, hz, Bool.false_eq_true, ↓reduceIte,
        mul_zero, zero_mul, star_zero, zero_add, mul_one, star_mul']
      ring
    · simp only [vec4, basisVec, hz, Bool.true_eq_false, ↓reduceIte,
        mul_zero, zero_mul, star_zero, add_zero, mul_one, star_mul']
      ring
  rw [hlhs_expand, r4s2_sum_factor_2]
  have hprop : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₁ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₁ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₁ ∘ w)
  have hprop2 : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₂ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₂ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₂ ∘ w)
  simp_rw [hprop, hprop2]
  rw [Fintype.sum_eq_single (y₁ (w 1)) (fun b₁ hb₁ => by
    simp [vec4, r4s2_vec4_rot_basisVec_apply, basisVec, hb₁.symm])]
  rw [Fintype.sum_eq_single (y₂ (w 1)) (fun b₁' hb₁' => by
    simp [vec4, r4s2_vec4_rot_basisVec_apply, basisVec, hb₁'.symm])]
  simp only [vec4, Function.comp_apply, r4s2_vec4_rot_basisVec_apply, basisVec, ↓reduceIte, mul_one]
  rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [r4s2_rotOnWire_apply, hx₁.symm])]
  rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [r4s2_rotOnWire_apply, hx₂.symm])]
  simp only [r4s2_rotOnWire_apply, ↓reduceIte, r4_traceAndSetWire, Matrix.of_apply]
  have hrhs_expand : ∀ b₂ : Bool,
      σ (r₁, r4_setWire (w 2) b₂ y₁) (r₂, r4_setWire (w 2) b₂ y₂) =
        (∑ b₀ : Bool, ∑ b₃ : Bool,
          σ (r₁, r4s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, r4s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          (resourceVec θ (y₁ (w 0)) * basisVec false (y₁ (w 3))) *
          star (resourceVec θ (y₂ (w 0)) * basisVec false (y₂ (w 3))) := by
    intro b₂
    have step0 := congrFun (congrFun h0 (r₁, r4_setWire (w 2) b₂ y₁)) (r₂, r4_setWire (w 2) b₂ y₂)
    simp only [r4_traceAndSetWire, Matrix.of_apply,
      r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 2))] at step0
    rw [← step0]
    have step3 : ∀ b₀ : Bool,
        σ (r₁, r4_setWire (w 0) b₀ (r4_setWire (w 2) b₂ y₁))
          (r₂, r4_setWire (w 0) b₀ (r4_setWire (w 2) b₂ y₂)) =
        (∑ b₃ : Bool,
          σ (r₁, r4s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, r4s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          basisVec false (y₁ (w 3)) * star (basisVec false (y₂ (w 3))) := by
      intro b₀
      have s := congrFun (congrFun h3 (r₁, r4_setWire (w 0) b₀ (r4_setWire (w 2) b₂ y₁)))
        (r₂, r4_setWire (w 0) b₀ (r4_setWire (w 2) b₂ y₂))
      simp only [r4_traceAndSetWire, Matrix.of_apply,
        r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 0)),
        r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 2))] at s
      have hpatch : ∀ (y : Qubits N) (b₃ : Bool),
          r4_setWire (w 3) b₃ (r4_setWire (w 0) b₀ (r4_setWire (w 2) b₂ y)) =
            r4s2_patchWires w y ![b₀, y (w 1), b₂, b₃] := by
        intro y b₃
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩
          rw [r4s2_patchWires_apply_w]
          fin_cases i
          · simp [r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 3)),
              r4s2_setWire_self]
          · simp [r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 3)),
              r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 0)),
              r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 2))]
          · simp [r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 3)),
              r4s2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 0)),
              r4s2_setWire_self]
          · simp [r4s2_setWire_self]
        · have hne3 : a ≠ w 3 := fun h => ha ⟨3, h.symm⟩
          have hne0 : a ≠ w 0 := fun h => ha ⟨0, h.symm⟩
          have hne2 : a ≠ w 2 := fun h => ha ⟨2, h.symm⟩
          rw [r4s2_patchWires_apply_not_mem w y _ ha, r4s2_setWire_of_ne hne3,
            r4s2_setWire_of_ne hne0, r4s2_setWire_of_ne hne2]
      simp_rw [hpatch] at s
      exact s.symm
    simp_rw [step3]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₃ _ => by
      simp only [star_mul']; ring))
  simp_rw [hrhs_expand]
  have hswap_sum :
      S_σ (y₁ (w 1)) (y₂ (w 1)) =
      ∑ b₂ : Bool, ∑ b₀ : Bool, ∑ b₃ : Bool,
        σ (r₁, r4s2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
          (r₂, r4s2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃]) :=
    Finset.sum_comm
  rw [hswap_sum]
  simp only [star_mul', ← Finset.sum_mul, basisVec]
  ring

end Remark4Step2Helpers

section Remark4Step3Trunc

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

private lemma r4_isHermitian_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ((c : ℂ) • X).IsHermitian := by
  change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]

private lemma r4_traceNorm_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  simp [WildeQIT.traceNorm]

private def r4_truncDyadicGates (D : ℕ) : Set Gate :=
  CliffordT ∪ {g | ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j))}

private theorem r4_truncDyadicGates_isUnitary (D : ℕ) :
    ∀ g ∈ r4_truncDyadicGates D, g.IsUnitary := by
  rintro g (hg | ⟨j, _, _, rfl⟩)
  · exact r4s1_cliffordT_isUnitary g hg
  · exact r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)

open Classical in
private noncomputable def r4_truncA (D : ℕ) {n : ℕ} :
    AdaptiveCircuit dyadicGates n → AdaptiveCircuit (r4_truncDyadicGates D) n
  | .done => .done
  | .measure q next => .measure q (fun out => r4_truncA D (next out))
  | .gate g next =>
      if hg : g.gate ∈ CliffordT then
        .gate ⟨g.gate, Or.inl hg, g.wires⟩ (r4_truncA D next)
      else
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        if hjD : j ≤ D then
          .gate ⟨g.gate, Or.inr ⟨j, hj.1, hjD, hj.2⟩, g.wires⟩ (r4_truncA D next)
        else
          r4_truncA D next

open Classical in
private theorem r4_truncA_maxGates (D : ℕ) {n : ℕ} (A : AdaptiveCircuit dyadicGates n) :
    (r4_truncA D A).maxGates ≤ A.maxGates := by
  induction A with
  | done => simp [r4_truncA, AdaptiveCircuit.maxGates]
  | measure q next ih =>
      simp only [r4_truncA, AdaptiveCircuit.maxGates]
      exact max_le (le_trans (ih false) (le_max_left _ _)) (le_trans (ih true) (le_max_right _ _))
  | gate g next ih =>
      dsimp only [r4_truncA, AdaptiveCircuit.maxGates]
      split_ifs
      · simp only [AdaptiveCircuit.maxGates]; omega
      · simp only [AdaptiveCircuit.maxGates]; omega
      · exact le_trans ih (Nat.le_add_left _ _)

open Classical in
private theorem r4_truncA_close (D : ℕ) {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Real.pi / (2 : ℝ) ^ D ≤ δ) :
    ∀ (A : AdaptiveCircuit dyadicGates n) (m_ref : ℕ)
      (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ),
      WildeQIT.IsDensityOperator ρ →
      WildeQIT.traceDist ((r4_truncA D A).channelRef m_ref ρ) (A.channelRef m_ref ρ) ≤
        (A.maxGates : ℝ) * δ
  | .done, m_ref, ρ, _ => by
      simp [r4_truncA, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList,
        r4s1_traceDist_self, AdaptiveCircuit.maxGates]
  | .measure q next, m_ref, ρ, hρ => by
      dsimp only [r4_truncA]
      rw [r4s2_channelRef_measure, r4s2_channelRef_measure]
      rcases r4s1_proj_decomp_density q hρ with
        ⟨pf, pt, ρf, ρt, hpf0, hpt0, hpft, hρf, hρt, hdecf, hdect⟩
      change r4_unitConj (AdaptiveCircuit.proj q false) ρ = (pf : ℂ) • ρf at hdecf
      change r4_unitConj (AdaptiveCircuit.proj q true) ρ = (pt : ℂ) • ρt at hdect
      rw [hdecf, hdect, r4s2_channelRef_smul, r4s2_channelRef_smul,
        r4s2_channelRef_smul, r4s2_channelRef_smul]
      have hsub :
          (((pf : ℂ) • (r4_truncA D (next false)).channelRef m_ref ρf +
            (pt : ℂ) • (r4_truncA D (next true)).channelRef m_ref ρt) -
           ((pf : ℂ) • (next false).channelRef m_ref ρf +
            (pt : ℂ) • (next true).channelRef m_ref ρt)) =
          (pf : ℂ) • ((r4_truncA D (next false)).channelRef m_ref ρf -
            (next false).channelRef m_ref ρf) +
          (pt : ℂ) • ((r4_truncA D (next true)).channelRef m_ref ρt -
            (next true).channelRef m_ref ρt) := by
        simp only [smul_sub]
        abel
      have hHermf : ((r4_truncA D (next false)).channelRef m_ref ρf -
          (next false).channelRef m_ref ρf).IsHermitian :=
        (r4s1_channelRef_isHermitian _ hρf.1.isHermitian).sub
          (r4s1_channelRef_isHermitian _ hρf.1.isHermitian)
      have hHermt : ((r4_truncA D (next true)).channelRef m_ref ρt -
          (next true).channelRef m_ref ρt).IsHermitian :=
        (r4s1_channelRef_isHermitian _ hρt.1.isHermitian).sub
          (r4s1_channelRef_isHermitian _ hρt.1.isHermitian)
      have ihf := r4_truncA_close D hδ0 hδ (next false) m_ref ρf hρf
      have iht := r4_truncA_close D hδ0 hδ (next true) m_ref ρt hρt
      have hmaxf : ((next false).maxGates : ℝ) * δ ≤
          ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        exact_mod_cast le_max_left (next false).maxGates (next true).maxGates
      have hmaxt : ((next true).maxGates : ℝ) * δ ≤
          ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        exact_mod_cast le_max_right (next false).maxGates (next true).maxGates
      rw [WildeQIT.traceDist, hsub]
      have hadd := r4s1_traceNorm_add_le
        (r4_isHermitian_real_smul pf hHermf) (r4_isHermitian_real_smul pt hHermt)
      rw [r4s1_traceNorm_smul_of_nonneg hpf0 hHermf, r4s1_traceNorm_smul_of_nonneg hpt0 hHermt] at hadd
      calc WildeQIT.traceNorm
            ((pf : ℂ) • ((r4_truncA D (next false)).channelRef m_ref ρf -
                (next false).channelRef m_ref ρf) +
              (pt : ℂ) • ((r4_truncA D (next true)).channelRef m_ref ρt -
                (next true).channelRef m_ref ρt))
          ≤ pf * WildeQIT.traceNorm ((r4_truncA D (next false)).channelRef m_ref ρf -
              (next false).channelRef m_ref ρf) +
            pt * WildeQIT.traceNorm ((r4_truncA D (next true)).channelRef m_ref ρt -
              (next true).channelRef m_ref ρt) := hadd
        _ ≤ pf * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) +
            pt * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_trans ihf hmaxf) hpf0)
              (mul_le_mul_of_nonneg_left (le_trans iht hmaxt) hpt0)
        _ = (pf + pt) * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) := by ring
        _ = ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by rw [hpft, one_mul]
  | .gate g next, m_ref, ρ, hρ => by
      dsimp only [r4_truncA]
      have hU_g : embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        r4s1_embedOp_isUnitary (r4s1_dyadicGates_isUnitary g.gate g.mem) g.wires
      let ρ' := r4_unitConj (embedOp g.gate.mat g.wires) ρ
      have hρ' : WildeQIT.IsDensityOperator ρ' := r4s2_unitConj_isDensityOperator hU_g hρ
      by_cases hg : g.gate ∈ CliffordT
      · rw [dif_pos hg, r4s2_channelRef_gate, r4s2_channelRef_gate]
        have ih := r4_truncA_close D hδ0 hδ next m_ref ρ' hρ'
        refine le_trans ih ?_
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        simp only [AdaptiveCircuit.maxGates]
        exact_mod_cast Nat.le_add_left next.maxGates 1
      · rw [dif_neg hg]
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        by_cases hjD : j ≤ D
        · rw [dif_pos hjD, r4s2_channelRef_gate, r4s2_channelRef_gate]
          have ih := r4_truncA_close D hδ0 hδ next m_ref ρ' hρ'
          refine le_trans ih ?_
          refine mul_le_mul_of_nonneg_right ?_ hδ0
          simp only [AdaptiveCircuit.maxGates]
          exact_mod_cast Nat.le_add_left next.maxGates 1
        · rw [dif_neg hjD]
          have hj_gt : D + 1 ≤ j := by omega
          rw [r4s2_channelRef_gate]
          have hHerm1 : ((r4_truncA D next).channelRef m_ref ρ).IsHermitian :=
            r4s1_channelRef_isHermitian _ hρ.1.isHermitian
          have hHerm2 : (next.channelRef m_ref ρ).IsHermitian :=
            r4s1_channelRef_isHermitian _ hρ.1.isHermitian
          have hHerm3 : (next.channelRef m_ref ρ').IsHermitian :=
            r4s1_channelRef_isHermitian _ hρ'.1.isHermitian
          have htri := r4s1_traceDist_triangle hHerm1 hHerm2 hHerm3
          have h1 := r4_truncA_close D hδ0 hδ next m_ref ρ hρ
          have hcptp : WildeQIT.traceDist (next.channelRef m_ref ρ) (next.channelRef m_ref ρ') ≤
              WildeQIT.traceDist ρ ρ' :=
            r4s1_channelRef_cptp_traceNorm_le r4s1_dyadicGates_isUnitary next m_ref
              (hρ.1.isHermitian.sub hρ'.1.isHermitian) |> fun h => by
                simpa [WildeQIT.traceDist, r4s1_channelRef_sub] using h
          have hcomm : WildeQIT.traceDist ρ ρ' = WildeQIT.traceDist ρ' ρ := by
            unfold WildeQIT.traceDist
            rw [← r4_traceNorm_neg, neg_sub]
          let har : g.gate.arity = 1 := congrArg Gate.arity hj.2
          let q : Fin n := g.wires (Fin.cast har.symm 0)
          have hg_op : embedOp g.gate.mat g.wires = r4_rotOnWire (Real.pi / 2 ^ j) q := by
            rw [r4s1_embedOp_of_gate_eq hj.2 g.wires
              (⟨fun _ => q, fun i₁ i₂ _ => Subsingleton.elim (α := Fin 1) i₁ i₂⟩ : Fin 1 ↪ Fin n)
              (fun i => by rw [Fin.eq_zero i]; rfl)]
            rfl
          have hrot : WildeQIT.traceDist ρ' ρ ≤ 2 * |Real.pi / 2 ^ j| := by
            dsimp only [ρ']
            rw [hg_op]
            exact r4s1_traceDist_unitConj_rotOnWire_le (Real.pi / 2 ^ j) q hρ
          have hangle : 2 * |Real.pi / 2 ^ j| ≤ δ := by
            have hnonneg : 0 ≤ Real.pi / (2 : ℝ) ^ j := by positivity
            rw [abs_of_nonneg hnonneg]
            have hpow : (2 : ℝ) ^ (D + 1) ≤ (2 : ℝ) ^ j :=
              pow_le_pow_right₀ (by norm_num) hj_gt
            have hdiv : Real.pi / (2 : ℝ) ^ j ≤ Real.pi / (2 : ℝ) ^ (D + 1) :=
              div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hpow
            have h2div : 2 * (Real.pi / (2 : ℝ) ^ (D + 1)) = Real.pi / (2 : ℝ) ^ D := by
              rw [pow_succ]; ring
            linarith
          have hadd : (next.maxGates : ℝ) * δ + δ =
              ((AdaptiveCircuit.gate g next).maxGates : ℝ) * δ := by
            simp only [AdaptiveCircuit.maxGates]
            push_cast; ring
          linarith

end Remark4Step3Trunc

section Remark4Step4Halving

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

private def r4_hqMaxSteps {k : ℕ} : HalvingQuery k → ℕ
  | .stop => 0
  | .gate _ rest => 1 + r4_hqMaxSteps rest
  | .oracle _ rest => 1 + r4_hqMaxSteps rest
  | .measure _ rest => max (r4_hqMaxSteps (rest false)) (r4_hqMaxSteps (rest true))

private def r4_liftAdaptiveUniv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    AdaptiveCircuit Set.univ k → AdaptiveCircuit Set.univ N
  | .done => .done
  | .gate g next =>
      .gate ⟨g.gate, Set.mem_univ _, g.wires.trans emb⟩ (r4_liftAdaptiveUniv emb next)
  | .measure q next =>
      .measure (emb q) (fun b => r4_liftAdaptiveUniv emb (next b))

private theorem r4_embedOp_proj {k N : ℕ} (emb : Fin k ↪ Fin N) (q : Fin k) (b : Bool) :
    embedOp (AdaptiveCircuit.proj q b) emb = AdaptiveCircuit.proj (emb q) b := by
  ext y z
  simp only [embedOp, AdaptiveCircuit.proj, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range emb → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ emb = z ∘ emb
      · exfalso; apply hyz; funext a
        by_cases ha : a ∈ Set.range emb
        · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
        · exact h1 a ha
      · rw [if_neg h2]
    · rw [if_neg h1]

private theorem r4_liftAdaptiveUniv_krausList {k N : ℕ} (emb : Fin k ↪ Fin N)
    (B : AdaptiveCircuit Set.univ k) :
    (r4_liftAdaptiveUniv emb B).krausList = B.krausList.map (fun K => embedOp K emb) := by
  induction B with
  | done => simp [r4_liftAdaptiveUniv, AdaptiveCircuit.krausList, embedOp_one]
  | gate g next ih =>
      simp only [r4_liftAdaptiveUniv, AdaptiveCircuit.krausList, ih, List.map_map]
      refine List.map_congr_left fun K _ => ?_
      simp only [Function.comp_apply]
      rw [← r4s1_embedOp_trans, ← r4s1_embedOp_mul]
  | measure q next ih =>
      simp only [r4_liftAdaptiveUniv, AdaptiveCircuit.krausList, ih false, ih true,
        List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun K _ => ?_
        simp only [Function.comp_apply]
        rw [← r4_embedOp_proj emb q false, ← r4s1_embedOp_mul]
      · refine List.map_congr_left fun K _ => ?_
        simp only [Function.comp_apply]
        rw [← r4_embedOp_proj emb q true, ← r4s1_embedOp_mul]

private noncomputable def r4_remCard {k N : ℕ} (emb : Fin k ↪ Fin N) : ℕ :=
  Fintype.card {q : Fin N // q ∉ Set.range emb}

private noncomputable def r4_remEquiv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    {q : Fin N // q ∉ Set.range emb} ≃ Fin (r4_remCard emb) :=
  Fintype.equivFin _

open Classical in
private noncomputable def r4_qubitSplitEquiv {k N : ℕ} (emb : Fin k ↪ Fin N) :
    Qubits N ≃ Qubits (r4_remCard emb) × Qubits k where
  toFun y := (fun j => y ((r4_remEquiv emb).symm j).1, y ∘ emb)
  invFun p := fun q =>
    if h : q ∈ Set.range emb then p.2 (Classical.choose h) else p.1 (r4_remEquiv emb ⟨q, h⟩)
  left_inv y := by
    funext q
    by_cases h : q ∈ Set.range emb
    · simp only [dif_pos h, Function.comp_apply]
      rw [Classical.choose_spec h]
    · simp only [dif_neg h]
      rw [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨r, z⟩
    refine Prod.ext ?_ ?_
    · funext j
      have hj : ((r4_remEquiv emb).symm j).1 ∉ Set.range emb := ((r4_remEquiv emb).symm j).2
      simp only [dif_neg hj, Subtype.coe_eta, Equiv.apply_symm_apply]
    · funext i
      have hi : emb i ∈ Set.range emb := ⟨i, rfl⟩
      simp only [Function.comp_apply, dif_pos hi]
      exact congrArg z (emb.injective (Classical.choose_spec hi))

private noncomputable def r4_refCard {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) : ℕ :=
  Fintype.card (Fin m_ref × Qubits (r4_remCard emb))

private noncomputable def r4_refEquiv {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) :
    Fin m_ref × Qubits (r4_remCard emb) ≃ Fin (r4_refCard m_ref emb) :=
  Fintype.equivFin _

private noncomputable def r4_idxEquiv {k N : ℕ} (m_ref : ℕ) (emb : Fin k ↪ Fin N) :
    Fin m_ref × Qubits N ≃ Fin (r4_refCard m_ref emb) × Qubits k where
  toFun p := (r4_refEquiv m_ref emb (p.1, (r4_qubitSplitEquiv emb p.2).1), (r4_qubitSplitEquiv emb p.2).2)
  invFun q := ((r4_refEquiv m_ref emb |>.symm q.1).1,
    (r4_qubitSplitEquiv emb).symm ((r4_refEquiv m_ref emb |>.symm q.1).2, q.2))
  left_inv p := by
    rcases p with ⟨i, y⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨R, z⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

private lemma r4_idxEquiv_symm_snd_comp {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (R : Fin (r4_refCard m_ref emb)) (z : Qubits k) :
    ((r4_idxEquiv m_ref emb).symm (R, z)).2 ∘ emb = z := by
  have h := congrArg (fun p : (Fin (r4_remCard emb) → Bool) × Qubits k => p.2)
    ((r4_qubitSplitEquiv emb).apply_symm_apply ((r4_refEquiv m_ref emb |>.symm R).2, z))
  simpa [r4_idxEquiv, r4_qubitSplitEquiv] using h

private lemma r4_idxEquiv_symm_rem {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (R : Fin (r4_refCard m_ref emb)) (z : Qubits k) (j : Fin (r4_remCard emb)) :
    ((r4_idxEquiv m_ref emb).symm (R, z)).2 ((r4_remEquiv emb).symm j).1 =
      ((r4_refEquiv m_ref emb).symm R).2 j := by
  have h := congrArg (fun p => p.1 j)
    ((r4_qubitSplitEquiv emb).apply_symm_apply ((r4_refEquiv m_ref emb |>.symm R).2, z))
  simpa [r4_idxEquiv, r4_qubitSplitEquiv] using h

private lemma r4_kron_embedOp_submatrix {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (K : Matrix (Qubits k) (Qubits k) ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb).submatrix
        (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      (1 : Matrix (Fin (r4_refCard m_ref emb)) (Fin (r4_refCard m_ref emb)) ℂ) ⊗ₖ K := by
  ext ⟨R₁, z₁⟩ ⟨R₂, z₂⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    embedOp, Matrix.of_apply]
  have hcomp₁ := r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₁ z₁
  have hcomp₂ := r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₂ z₂
  change (if ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
      ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).1 then (1 : ℂ) else 0) *
      (if ∀ a : Fin N, a ∉ Set.range emb →
        ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2 a = ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2 a
      then K (((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2 ∘ emb)
             (((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2 ∘ emb) else 0) =
    (if R₁ = R₂ then (1 : ℂ) else 0) * K z₁ z₂
  rw [hcomp₁, hcomp₂]
  have hiff : (((r4_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
      ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).1 ∧
      ∀ a : Fin N, a ∉ Set.range emb →
        ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2 a =
        ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2 a) ↔ R₁ = R₂ := by
    constructor
    · rintro ⟨hfst, ha⟩
      apply (r4_refEquiv m_ref emb).symm.injective
      refine Prod.ext hfst (funext fun j => ?_)
      have hj : ((r4_remEquiv emb).symm j).1 ∉ Set.range emb := ((r4_remEquiv emb).symm j).2
      have h1 := r4_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₁ j
      have h2 := r4_idxEquiv_symm_rem (m_ref := m_ref) emb R₂ z₂ j
      rw [← h1, ← h2]
      exact ha _ hj
    · rintro rfl
      refine ⟨rfl, fun a ha => ?_⟩
      let j := r4_remEquiv emb ⟨a, ha⟩
      have h1 := r4_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₁ j
      have h2 := r4_idxEquiv_symm_rem (m_ref := m_ref) emb R₁ z₂ j
      have hja : ((r4_remEquiv emb).symm j).1 = a := by
        simp [j]
      rw [hja] at h1 h2
      rw [h1, h2]
  by_cases hR : R₁ = R₂
  · have hpair := hiff.mpr hR
    rw [if_pos hR, if_pos hpair.1, if_pos hpair.2]
  · rw [if_neg hR, zero_mul]
    by_cases hfst : ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).1 =
        ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).1
    · have hnot : ¬ ∀ a : Fin N, a ∉ Set.range emb →
          ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2 a =
          ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2 a :=
        fun ha => hR (hiff.mp ⟨hfst, ha⟩)
      rw [if_neg hnot, mul_zero]
    · rw [if_neg hfst, zero_mul]

private lemma r4_list_sum_submatrix {α β : Type*} (e : β ≃ α)
    (l : List (Matrix α α ℂ)) :
    l.sum.submatrix e e = (l.map fun M => M.submatrix e e).sum := by
  induction l with
  | nil => ext x y; simp
  | cons M ms ih =>
      simp only [List.sum_cons, List.map_cons, ← ih]
      ext x y; simp

private theorem r4_liftAdaptiveUniv_channelRef_submatrix {k N m_ref : ℕ}
    (emb : Fin k ↪ Fin N) (B : AdaptiveCircuit Set.univ k)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    ((r4_liftAdaptiveUniv emb B).channelRef m_ref σ).submatrix
        (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      B.channelRef (r4_refCard m_ref emb)
        (σ.submatrix (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm) := by
  let E := r4_idxEquiv m_ref emb
  dsimp only [AdaptiveCircuit.channelRef]
  rw [r4_liftAdaptiveUniv_krausList, List.map_map, r4_list_sum_submatrix, List.map_map]
  congr 1
  refine List.map_congr_left fun K _ => ?_
  dsimp only [Function.comp_apply]
  have hsub1 := r4_kron_embedOp_submatrix (m_ref := m_ref) emb K
  have hsub1H : (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb)ᴴ).submatrix
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      ((1 : Matrix (Fin (r4_refCard m_ref emb)) (Fin (r4_refCard m_ref emb)) ℂ) ⊗ₖ K)ᴴ := by
    calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb)ᴴ).submatrix
          (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm
        = (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ embedOp K emb).submatrix
            (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm)ᴴ := rfl
      _ = ((1 : Matrix (Fin (r4_refCard m_ref emb)) (Fin (r4_refCard m_ref emb)) ℂ) ⊗ₖ K)ᴴ := by
          rw [hsub1]
  rw [← Matrix.submatrix_mul_equiv _ _ (r4_idxEquiv m_ref emb).symm
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm,
    ← Matrix.submatrix_mul_equiv _ _ (r4_idxEquiv m_ref emb).symm
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm, hsub1, hsub1H]

private lemma r4_setWire_idxEquiv_symm {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (i : Fin k) (b : Bool) (R : Fin (r4_refCard m_ref emb)) (z : Qubits k) :
    r4_setWire (emb i) b ((r4_idxEquiv m_ref emb).symm (R, z)).2 =
      ((r4_idxEquiv m_ref emb).symm (R, r4_setWire i b z)).2 := by
  apply (r4_qubitSplitEquiv emb).injective
  refine Prod.ext ?_ ?_
  · funext j
    have hj : ((r4_remEquiv emb).symm j).1 ∉ Set.range emb := ((r4_remEquiv emb).symm j).2
    have hne : ((r4_remEquiv emb).symm j).1 ≠ emb i := fun h => hj ⟨i, h.symm⟩
    change r4_setWire (emb i) b ((r4_idxEquiv m_ref emb).symm (R, z)).2
        ((r4_remEquiv emb).symm j).1 =
      ((r4_idxEquiv m_ref emb).symm (R, r4_setWire i b z)).2 ((r4_remEquiv emb).symm j).1
    rw [r4s2_setWire_of_ne hne, r4_idxEquiv_symm_rem, r4_idxEquiv_symm_rem]
  · funext l
    change r4_setWire (emb i) b ((r4_idxEquiv m_ref emb).symm (R, z)).2 (emb l) =
      ((r4_idxEquiv m_ref emb).symm (R, r4_setWire i b z)).2 (emb l)
    have hcomp₁ := congrFun (r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R z) l
    have hcomp₂ := congrFun (r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R (r4_setWire i b z)) l
    dsimp only [Function.comp_apply] at hcomp₁ hcomp₂
    by_cases hli : l = i
    · subst hli
      rw [r4s2_setWire_self]
      change _ = ((r4_idxEquiv m_ref emb).symm (R, r4_setWire l b z)).2 (emb l)
      rw [hcomp₂, r4s2_setWire_self]
    · have hne : emb l ≠ emb i := fun h => hli (emb.injective h)
      rw [r4s2_setWire_of_ne hne]
      change ((r4_idxEquiv m_ref emb).symm (R, z)).2 (emb l) =
        ((r4_idxEquiv m_ref emb).symm (R, r4_setWire i b z)).2 (emb l)
      rw [hcomp₁, hcomp₂, r4s2_setWire_of_ne hli]

private theorem r4_traceAndSetWire_submatrix {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (i : Fin k) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r4_traceAndSetWire (emb i) v σ).submatrix
        (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      r4_traceAndSetWire i v
        (σ.submatrix (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm) := by
  ext ⟨R₁, z₁⟩ ⟨R₂, z₂⟩
  simp only [Matrix.submatrix_apply, r4_traceAndSetWire, Matrix.of_apply]
  have hcomp₁ := congrFun (r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₁ z₁) i
  have hcomp₂ := congrFun (r4_idxEquiv_symm_snd_comp (m_ref := m_ref) emb R₂ z₂) i
  dsimp only [Function.comp_apply] at hcomp₁ hcomp₂
  change (∑ b : Bool, σ (((r4_idxEquiv m_ref emb).symm (R₁, z₁)).1,
        r4_setWire (emb i) b ((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2)
      (((r4_idxEquiv m_ref emb).symm (R₂, z₂)).1,
        r4_setWire (emb i) b ((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2)) *
      v (((r4_idxEquiv m_ref emb).symm (R₁, z₁)).2 (emb i)) *
      star (v (((r4_idxEquiv m_ref emb).symm (R₂, z₂)).2 (emb i))) = _
  rw [hcomp₁, hcomp₂]
  simp_rw [r4_setWire_idxEquiv_symm]
  refine congrArg (fun x => x * v (z₁ i) * star (v (z₂ i))) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rfl

private theorem r4_unitConj_embedOp_submatrix {k r N m_ref : ℕ}
    (emb_sub : Fin r ↪ Fin k) (emb : Fin k ↪ Fin N)
    (U : Matrix (Qubits r) (Qubits r) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r4_unitConj (embedOp U (emb_sub.trans emb)) σ).submatrix
        (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      r4_unitConj (embedOp U emb_sub)
        (σ.submatrix (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm) := by
  dsimp only [r4_unitConj]
  rw [← r4s1_embedOp_trans U emb_sub emb]
  have h1 := r4_kron_embedOp_submatrix (m_ref := m_ref) emb (embedOp U emb_sub)
  have h1H : (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
      embedOp (embedOp U emb_sub) emb)ᴴ).submatrix
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
      ((1 : Matrix (Fin (r4_refCard m_ref emb)) (Fin (r4_refCard m_ref emb)) ℂ) ⊗ₖ
        embedOp U emb_sub)ᴴ := by
    calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
            embedOp (embedOp U emb_sub) emb)ᴴ).submatrix
          (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm
        = (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
            embedOp (embedOp U emb_sub) emb).submatrix
            (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm)ᴴ := rfl
      _ = ((1 : Matrix (Fin (r4_refCard m_ref emb)) (Fin (r4_refCard m_ref emb)) ℂ) ⊗ₖ
            embedOp U emb_sub)ᴴ := by rw [h1]
  rw [← Matrix.submatrix_mul_equiv _ _ (r4_idxEquiv m_ref emb).symm
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm,
    ← Matrix.submatrix_mul_equiv _ _ (r4_idxEquiv m_ref emb).symm
      (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm, h1, h1H]

private noncomputable def r4_resetScratch {N : ℕ} :
    (k : ℕ) → (Fin k → Fin N) → AdaptiveCircuit CliffordTS N → AdaptiveCircuit CliffordTS N
  | 0, _, cont => cont
  | k + 1, w, cont =>
      r4s2_resetWireCirc (w (Fin.last k)) (r4_resetScratch k (fun r => w r.castSucc) cont)

private theorem r4_resetScratch_maxGates {N : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (cont : AdaptiveCircuit CliffordTS N),
      (r4_resetScratch k w cont).maxGates = 4 * k + cont.maxGates
  | 0, _, cont => by simp [r4_resetScratch]
  | k + 1, w, cont => by
      dsimp only [r4_resetScratch]
      rw [r4s2_resetWireCirc_maxGates, r4_resetScratch_maxGates k]
      omega

private theorem r4_resetScratch_maxCountIn_tGate {N : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (cont : AdaptiveCircuit CliffordTS N),
      (r4_resetScratch k w cont).maxCountIn {tGate} = cont.maxCountIn {tGate}
  | 0, _, cont => by simp [r4_resetScratch]
  | k + 1, w, cont => by
      dsimp only [r4_resetScratch]
      rw [r4s2_resetWireCirc_maxCountIn_tGate, r4_resetScratch_maxCountIn_tGate k]

private noncomputable def r4_traceAndSetAll {N m_ref : ℕ} :
    (k : ℕ) → (Fin k → Fin N) → (Bool → ℂ) →
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ
  | 0, _, _, σ => σ
  | k + 1, w, v, σ =>
      r4_traceAndSetAll k (fun r => w r.castSucc) v (r4_traceAndSetWire (w (Fin.last k)) v σ)

private theorem r4_resetScratch_channelRef {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (cont : AdaptiveCircuit CliffordTS N)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r4_resetScratch k w cont).channelRef m_ref σ =
        cont.channelRef m_ref (r4_traceAndSetAll k w (basisVec false) σ)
  | 0, _, _, _ => rfl
  | k + 1, w, cont, σ => by
      dsimp only [r4_resetScratch, r4_traceAndSetAll]
      rw [r4s2_resetWireCirc_channelRef, r4_resetScratch_channelRef k]

private theorem r4_traceAndSetAll_submatrix {k_emb N m_ref : ℕ} (emb : Fin k_emb ↪ Fin N) :
    ∀ (k : ℕ) (w : Fin k → Fin k_emb) (v : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r4_traceAndSetAll k (fun r => emb (w r)) v σ).submatrix
          (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm =
        r4_traceAndSetAll k w v
          (σ.submatrix (r4_idxEquiv m_ref emb).symm (r4_idxEquiv m_ref emb).symm)
  | 0, _, _, _ => rfl
  | k + 1, w, v, σ => by
      dsimp only [r4_traceAndSetAll]
      rw [r4_traceAndSetAll_submatrix emb k (fun r => w r.castSucc) v
          (r4_traceAndSetWire (emb (w (Fin.last k))) v σ),
        r4_traceAndSetWire_submatrix emb (w (Fin.last k)) v σ]

private theorem r4_traceAndSetAll_add {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (σ₁ σ₂ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r4_traceAndSetAll k w v (σ₁ + σ₂) =
        r4_traceAndSetAll k w v σ₁ + r4_traceAndSetAll k w v σ₂
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, σ₁, σ₂ => by
      dsimp only [r4_traceAndSetAll]
      rw [r4s2_traceAndSetWire_add, r4_traceAndSetAll_add k]

private theorem r4_traceAndSetAll_smul {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ) (c : ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r4_traceAndSetAll k w v (c • σ) = c • r4_traceAndSetAll k w v σ
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, c, σ => by
      dsimp only [r4_traceAndSetAll]
      rw [r4s2_traceAndSetWire_smul, r4_traceAndSetAll_smul k]

private theorem r4_traceAndSetAll_comm_wire {N m_ref : ℕ} {q : Fin N} (uvec : Bool → ℂ) :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (hq : ∀ r : Fin k, q ≠ w r)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      r4_traceAndSetAll k w v (r4_traceAndSetWire q uvec σ) =
        r4_traceAndSetWire q uvec (r4_traceAndSetAll k w v σ)
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, hq, σ => by
      dsimp only [r4_traceAndSetAll]
      rw [r4s2_traceAndSetWire_comm (hq (Fin.last k)).symm,
        r4_traceAndSetAll_comm_wire uvec k (fun r => w r.castSucc) v
          (fun r => hq r.castSucc)]

private theorem r4_traceAndSetAll_of_hasPureWire {N m_ref : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin N) (v : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (∀ r : Fin k, r4_HasPureWire (w r) v σ) →
      r4_traceAndSetAll k w v σ = σ
  | 0, _, _, _, _ => rfl
  | k + 1, w, v, σ, hp => by
      dsimp only [r4_traceAndSetAll]
      rw [hp (Fin.last k), r4_traceAndSetAll_of_hasPureWire k _ v σ (fun r => hp r.castSucc)]

open Classical in
private lemma r4_traceAndSetAll_natAdd_aux {n a m_ref : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ a)
      (τ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ)
      (R₁ R₂ : Fin m_ref) (y₁ y₂ : Qubits (n + a)),
      r4_traceAndSetAll k (fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩)
        (basisVec false) τ (R₁, y₁) (R₂, y₂) =
      if (∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false ∧
          y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false) then
        ∑ j : Qubits k,
          τ (R₁, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
              then j (Classical.choose h) else y₁ q)
            (R₂, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
              then j (Classical.choose h) else y₂ q)
      else 0
  | 0, hk, τ, R₁, R₂, y₁, y₂ => by
      simp only [r4_traceAndSetAll, Fin.forall_fin_zero, ↓reduceIte]
      rw [Fintype.sum_subsingleton _ (fun r : Fin 0 => Fin.elim0 r)]
      have hnone : ∀ (y : Qubits (n + a)),
          (fun q => if h : ∃ r : Fin 0, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
            then (fun r : Fin 0 => Fin.elim0 r) (Classical.choose h) else y q) = y := by
        intro y; funext q
        have hnot : ¬ ∃ r : Fin 0, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q :=
          fun ⟨r, _⟩ => Fin.elim0 r
        simp
      rw [hnone y₁, hnone y₂]
  | k + 1, hk, τ, R₁, R₂, y₁, y₂ => by
      dsimp only [r4_traceAndSetAll]
      let q_last : Fin (n + a) := Fin.natAdd n ⟨k, hk⟩
      have hk' : k ≤ a := Nat.le_of_succ_le hk
      change r4_traceAndSetAll k (fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩)
          (basisVec false) (r4_traceAndSetWire q_last (basisVec false) τ) (R₁, y₁) (R₂, y₂) = _
      rw [r4_traceAndSetAll_natAdd_aux k hk' (r4_traceAndSetWire q_last (basisVec false) τ) R₁ R₂ y₁ y₂]
      have hiff_all :
          (∀ r : Fin (k + 1), y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false ∧
            y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩) = false) ↔
          ((∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false ∧
            y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false) ∧
            (y₁ q_last = false ∧ y₂ q_last = false)) := by
        rw [Fin.forall_fin_succ']
        rfl
      have hsum_term : ∀ j : Qubits k,
          let f := fun r : Fin k => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩
          let y₁' := fun q => if h : ∃ r : Fin k, f r = q then j (Classical.choose h) else y₁ q
          let y₂' := fun q => if h : ∃ r : Fin k, f r = q then j (Classical.choose h) else y₂ q
          r4_traceAndSetWire q_last (basisVec false) τ (R₁, y₁') (R₂, y₂') =
            if y₁ q_last = false ∧ y₂ q_last = false then
              ∑ b : Bool,
                τ (R₁, r4_setWire q_last b y₁') (R₂, r4_setWire q_last b y₂')
            else 0 := by
        intro j f y₁' y₂'
        have hnot1 : ¬ ∃ r : Fin k, f r = q_last := by
          rintro ⟨r, hr⟩
          have hv := congrArg Fin.val hr
          simp only [f, q_last, Fin.val_natAdd] at hv
          have hrlt := r.2; omega
        have hy₁'_last : y₁' q_last = y₁ q_last := by simp [y₁', hnot1]
        have hy₂'_last : y₂' q_last = y₂ q_last := by simp [y₂', hnot1]
        simp only [r4_traceAndSetWire, Matrix.of_apply, hy₁'_last, hy₂'_last]
        by_cases hy1 : y₁ q_last = false <;> by_cases hy2 : y₂ q_last = false <;>
          simp [basisVec, hy1, hy2]
      by_cases hprev : ∀ r : Fin k, y₁ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false ∧
          y₂ (Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩) = false
      · rw [if_pos hprev]
        by_cases hlast : y₁ q_last = false ∧ y₂ q_last = false
        · rw [if_pos (hiff_all.mpr ⟨hprev, hlast⟩)]
          have hsum_congr :
              (∑ j : Qubits k,
                r4_traceAndSetWire q_last (basisVec false) τ
                  (R₁, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₁ q)
                  (R₂, fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₂ q)) =
              ∑ j : Qubits k, ∑ b : Bool,
                τ (R₁, r4_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₁ q))
                  (R₂, r4_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                    then j (Classical.choose h) else y₂ q)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsum_term j, if_pos hlast]
          rw [hsum_congr]
          let snocE : Qubits k × Bool ≃ Qubits (k + 1) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
              left_inv := fun ⟨j, b⟩ => Prod.ext
                (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
              right_inv := fun f => funext fun i => by
                induction i using Fin.lastCases with
                | last => simp [Fin.snoc_last]
                | cast r => simp [Fin.snoc_castSucc] }
          let g₀ : Qubits (k + 1) → ℂ := fun j' =>
            τ (R₁, fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then j' (Classical.choose h) else y₁ q)
              (R₂, fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then j' (Classical.choose h) else y₂ q)
          have hsum_eq := Fintype.sum_equiv snocE (fun p => g₀ (snocE p)) g₀ (fun _ => rfl)
          dsimp only [g₀, snocE, Equiv.coe_fn_mk] at hsum_eq
          rw [← hsum_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          have hpatch : ∀ (y : Qubits (n + a)),
              r4_setWire q_last b (fun q => if h : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
                then j (Classical.choose h) else y q) =
              fun q => if h : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q
                then (Fin.snoc j b : Qubits (k + 1)) (Classical.choose h) else y q := by
            intro y; funext q
            by_cases hql : q = q_last
            · subst hql
              rw [r4s2_setWire_self]
              have hex : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q_last :=
                ⟨Fin.last k, rfl⟩
              rw [dif_pos hex]
              have hch : Classical.choose hex = Fin.last k := by
                have hspec := congrArg Fin.val (Classical.choose_spec hex)
                change n + (Classical.choose hex).1 = n + k at hspec
                ext; exact Nat.add_left_cancel hspec
              rw [hch, Fin.snoc_last]
            · rw [r4s2_setWire_of_ne hql]
              by_cases hexk : ∃ r : Fin k, Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk'⟩ = q
              · have hexk1 : ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q := by
                  rcases hexk with ⟨r, hr⟩
                  exact ⟨r.castSucc, hr⟩
                rw [dif_pos hexk, dif_pos hexk1]
                have hch : Classical.choose hexk1 = (Classical.choose hexk).castSucc := by
                  have h1 := congrArg Fin.val (Classical.choose_spec hexk1)
                  have h2 := congrArg Fin.val (Classical.choose_spec hexk)
                  simp only [Fin.val_natAdd] at h1 h2
                  ext; simp only [Fin.val_castSucc]; omega
                rw [hch, Fin.snoc_castSucc]
              · have hnotk1 : ¬ ∃ r : Fin (k + 1), Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = q := by
                  rintro ⟨r, hr⟩
                  induction r using Fin.lastCases with
                  | last => exact hql hr.symm
                  | cast r₀ => exact hexk ⟨r₀, hr⟩
                rw [dif_neg hexk, dif_neg hnotk1]
          rw [hpatch y₁, hpatch y₂]
        · rw [if_neg (fun h => hlast (hiff_all.mp h).2)]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hsum_term j, if_neg hlast]
      · rw [if_neg hprev, if_neg (fun h => hprev (hiff_all.mp h).1)]

private theorem r4_traceAndSetAll_natAdd_eq {n a m_ref : ℕ}
    (τ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_traceAndSetAll a (Fin.natAdd n) (basisVec false) τ =
      r4_tensorAncVec (r4_ket0Anc a) (r4_partialTraceAnc τ) := by
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  have h := r4_traceAndSetAll_natAdd_aux (n := n) a le_rfl τ R₁ R₂ y₁ y₂
  have hfun : (fun r : Fin a => Fin.natAdd n ⟨r.1, lt_of_lt_of_le r.2 le_rfl⟩) = Fin.natAdd n := rfl
  rw [hfun] at h
  rw [h]
  simp only [r4_tensorAncVec, r4_partialTraceAnc, r4_ket0Anc, Matrix.of_apply]
  have hiff : (∀ r : Fin a, y₁ (Fin.natAdd n r) = false ∧ y₂ (Fin.natAdd n r) = false) ↔
      ((fun r : Fin a => y₁ (Fin.natAdd n r)) = (fun _ => false) ∧
       (fun r : Fin a => y₂ (Fin.natAdd n r)) = (fun _ => false)) := by
    constructor
    · intro h'; exact ⟨funext fun r => (h' r).1, funext fun r => (h' r).2⟩
    · rintro ⟨h1, h2⟩ r; exact ⟨congrFun h1 r, congrFun h2 r⟩
  by_cases h0 : ∀ r : Fin a, y₁ (Fin.natAdd n r) = false ∧ y₂ (Fin.natAdd n r) = false
  · have h0' := hiff.mp h0
    rw [if_pos h0, if_pos h0'.1, if_pos h0'.2, mul_one, star_one, mul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpatch : ∀ (y : Qubits (n + a)),
        (fun q => if h : ∃ r : Fin a, Fin.natAdd n r = q then j (Classical.choose h) else y q) =
        Fin.append (fun i : Fin n => y (Fin.castAdd a i)) j := by
      intro y; funext q
      induction q using Fin.addCases with
      | left i =>
          have hnot : ¬ ∃ r : Fin a, Fin.natAdd n r = Fin.castAdd a i := by
            rintro ⟨r, hr⟩
            have hv := congrArg Fin.val hr
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
          rw [dif_neg hnot, Fin.append_left]
      | right r =>
          have hex : ∃ r' : Fin a, Fin.natAdd n r' = Fin.natAdd n r := ⟨r, rfl⟩
          rw [dif_pos hex, Fin.append_right]
          exact congrArg j (Fin.natAdd_injective a n (Classical.choose_spec hex))
    rw [hpatch y₁, hpatch y₂]
  · rw [if_neg h0]
    by_cases h1 : (fun r : Fin a => y₁ (Fin.natAdd n r)) = (fun _ => false)
    · have h2 : (fun r : Fin a => y₂ (Fin.natAdd n r)) ≠ (fun _ => false) :=
        fun h2 => h0 (hiff.mpr ⟨h1, h2⟩)
      rw [if_neg h2, star_zero, mul_zero]
    · rw [if_neg h1, mul_zero, zero_mul]

private lemma r4_partialTraceAnc_hasPureWire_last {m_ref : ℕ} (a : ℕ)
    (τ : Matrix (Fin m_ref × Qubits (4 + a)) (Fin m_ref × Qubits (4 + a)) ℂ)
    (h3 : r4_HasPureWire (Fin.castAdd a (3 : Fin 4)) (basisVec false) τ) :
    r4_HasPureWire (3 : Fin 4) (basisVec false) (r4_partialTraceAnc τ) := by
  ext ⟨R₁, x₁⟩ ⟨R₂, x₂⟩
  simp only [r4_traceAndSetWire, r4_partialTraceAnc, Matrix.of_apply]
  conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := congrFun (congrFun h3 (R₁, Fin.append x₁ j)) (R₂, Fin.append x₂ j)
  simp only [r4_traceAndSetWire, Matrix.of_apply, Fin.append_left] at h1
  have happ : ∀ (x : Qubits 4) (b : Bool),
      Fin.append (r4_setWire 3 b x) j = r4_setWire (Fin.castAdd a 3) b (Fin.append x j) := by
    intro x b; funext q
    induction q using Fin.addCases with
    | left i =>
        rw [Fin.append_left]
        by_cases hi : i = 3
        · subst hi; simp [r4s2_setWire_self]
        · have hne : Fin.castAdd a i ≠ Fin.castAdd a 3 := fun h => hi (Fin.castAdd_injective 4 a h)
          rw [r4s2_setWire_of_ne hi, r4s2_setWire_of_ne hne, Fin.append_left]
    | right r =>
        have hne : Fin.natAdd 4 r ≠ Fin.castAdd a 3 := by
          intro h; have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        rw [Fin.append_right, r4s2_setWire_of_ne hne, Fin.append_right]
  simp_rw [happ]
  exact h1

private lemma r4_zeroLast_eq_of_hasPureWire {m_ref : ℕ}
    (ρ₄ : Matrix (Fin m_ref × Qubits 4) (Fin m_ref × Qubits 4) ℂ)
    (h3 : r4_HasPureWire (3 : Fin 4) (basisVec false) ρ₄) :
    let ρ₃ : Matrix (Fin m_ref × Qubits 3) (Fin m_ref × Qubits 3) ℂ :=
      Matrix.of fun p₁ p₂ => ρ₄ (p₁.1, Fin.snoc p₁.2 false) (p₂.1, Fin.snoc p₂.2 false)
    zeroLast ρ₃ = ρ₄ := by
  intro ρ₃
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  simp only [zeroLast, ρ₃, Matrix.of_apply]
  have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hlast]
  by_cases hy : y₁ 3 = false ∧ y₂ 3 = false
  · rw [if_pos hy]
    have hsnoc : ∀ (y : Qubits 4), y 3 = false →
        Fin.snoc (fun i : Fin 3 => y i.castSucc) false = y := by
      intro y hy3; funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy3.symm
      | cast i₀ => simp [Fin.snoc_castSucc]
    rw [hsnoc y₁ hy.1, hsnoc y₂ hy.2]
  · rw [if_neg hy]
    have hzero := congrFun (congrFun h3 (R₁, y₁)) (R₂, y₂)
    simp only [r4_traceAndSetWire, Matrix.of_apply] at hzero
    rw [← hzero]
    by_cases hy1 : y₁ 3 = false
    · have hy2 : y₂ 3 ≠ false := fun h => hy ⟨hy1, h⟩
      simp [basisVec, hy2]
    · simp [basisVec, hy1]

private lemma r4_tensorAncVec_ket0_unitConj_embedOp {a m_ref : ℕ}
    (U : Matrix (Qubits 4) (Qubits 4) ℂ)
    (ρ₄ : Matrix (Fin m_ref × Qubits 4) (Fin m_ref × Qubits 4) ℂ) :
    r4_tensorAncVec (r4_ket0Anc a) (r4_unitConj U ρ₄) =
      r4_unitConj (embedOp U ⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩)
        (r4_tensorAncVec (r4_ket0Anc a) ρ₄) := by
  ext ⟨R₁, y₁⟩ ⟨R₂, y₂⟩
  rw [r4s2_unitConj_apply]
  simp only [r4_tensorAncVec, Matrix.of_apply, r4s2_unitConj_apply]
  have hemb : ∀ (y x : Qubits (4 + a)),
      embedOp U ⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ y x =
        if (fun r : Fin a => y (Fin.natAdd 4 r)) = (fun r : Fin a => x (Fin.natAdd 4 r)) then
          U (fun i => y (Fin.castAdd a i)) (fun i => x (Fin.castAdd a i))
        else 0 := by
    intro y x
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ q : Fin (4 + a),
        q ∉ Set.range (⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ : Fin 4 ↪ Fin (4 + a)) →
        y q = x q) ↔
        (fun r : Fin a => y (Fin.natAdd 4 r)) = (fun r : Fin a => x (Fin.natAdd 4 r)) := by
      constructor
      · intro h; funext r; apply h
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        dsimp at hv
        have hilt := i.2; omega
      · intro h q hq
        induction q using Fin.addCases with
        | left i => exact False.elim (hq ⟨i, rfl⟩)
        | right r => exact congrFun h r
    by_cases h1 : ∀ q : Fin (4 + a),
        q ∉ Set.range (⟨Fin.castAdd a, Fin.castAdd_injective 4 a⟩ : Fin 4 ↪ Fin (4 + a)) →
        y q = x q
    · rw [if_pos h1, if_pos (hiff.mp h1)]; rfl
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  simp only [hemb]
  have hsplit : ∀ (f : Qubits (4 + a) → ℂ),
      (∑ x : Qubits (4 + a), f x) =
        ∑ z : Qubits 4, ∑ w : Qubits a, f (Fin.append z w) := by
    intro f
    let eqv : Qubits 4 × Qubits a ≃ Qubits (4 + a) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun x => (fun i => x (Fin.castAdd a i), fun r => x (Fin.natAdd 4 r))
        left_inv := fun p => Prod.ext (funext fun i => Fin.append_left _ _ i)
          (funext fun r => Fin.append_right _ _ r)
        right_inv := fun x => funext fun q => Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun r => Fin.append_right _ _ r) q }
    rw [← Fintype.sum_equiv eqv (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)]
    exact Fintype.sum_prod_type _
  rw [hsplit]
  have h1 : ∀ z₁ : Qubits 4, ∀ w₁ : Qubits a,
      (∑ x₂ : Qubits (4 + a),
        (if (fun r => y₁ (Fin.natAdd 4 r)) = (fun r => (Fin.append z₁ w₁) (Fin.natAdd 4 r))
         then U (fun i => y₁ (Fin.castAdd a i)) (fun i => (Fin.append z₁ w₁) (Fin.castAdd a i)) else 0) *
        (ρ₄ (R₁, fun i => (Fin.append z₁ w₁) (Fin.castAdd a i)) (R₂, fun i => x₂ (Fin.castAdd a i)) *
          r4_ket0Anc a (fun r => (Fin.append z₁ w₁) (Fin.natAdd 4 r)) *
          star (r4_ket0Anc a (fun r => x₂ (Fin.natAdd 4 r)))) *
        star (if (fun r => y₂ (Fin.natAdd 4 r)) = (fun r => x₂ (Fin.natAdd 4 r))
              then U (fun i => y₂ (Fin.castAdd a i)) (fun i => x₂ (Fin.castAdd a i)) else 0)) =
      if w₁ = (fun _ => false) ∧ (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false) ∧
          (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false) then
        ∑ z₂ : Qubits 4,
          U (fun i => y₁ (Fin.castAdd a i)) z₁ * ρ₄ (R₁, z₁) (R₂, z₂) *
            star (U (fun i => y₂ (Fin.castAdd a i)) z₂)
      else 0 := by
    intro z₁ w₁
    rw [hsplit]
    have hleft1 : (fun i : Fin 4 => Fin.append z₁ w₁ (Fin.castAdd a i)) = z₁ :=
      funext fun i => Fin.append_left z₁ w₁ i
    have hright1 : (fun r : Fin a => Fin.append z₁ w₁ (Fin.natAdd 4 r)) = w₁ :=
      funext fun r => Fin.append_right z₁ w₁ r
    rw [hleft1, hright1]
    by_cases hw1 : w₁ = (fun _ => false)
    · subst hw1
      by_cases hy1 : (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false)
      · rw [if_pos hy1]
        have hket1 : r4_ket0Anc a (fun _ : Fin a => false) = 1 := by simp [r4_ket0Anc]
        rw [hket1]
        simp only [mul_one]
        by_cases hy2 : (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false)
        · simp only [hy1, hy2, and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin a => false)]
          · have hleft2 : (fun i : Fin 4 => Fin.append z₂ (fun _ => false) (Fin.castAdd a i)) = z₂ :=
              funext fun i => Fin.append_left _ _ i
            have hright2 : (fun r : Fin a => Fin.append z₂ (fun _ => false) (Fin.natAdd 4 r)) =
                fun _ => false := funext fun r => Fin.append_right _ _ r
            rw [hleft2, hright2, hket1, if_pos rfl, star_one, mul_one]
          · intro w₂ _ hw₂
            have hright2 : (fun r : Fin a => Fin.append z₂ w₂ (Fin.natAdd 4 r)) = w₂ :=
              funext fun r => Fin.append_right z₂ w₂ r
            rw [hright2]
            have hket0 : r4_ket0Anc a w₂ = 0 := by simp [r4_ket0Anc, hw₂]
            rw [hket0, star_zero, mul_zero, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (fun h => hy2 h.2.2)]
          refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun w₂ _ => ?_
          have hright2 : (fun r : Fin a => Fin.append z₂ w₂ (Fin.natAdd 4 r)) = w₂ :=
            funext fun r => Fin.append_right z₂ w₂ r
          rw [hright2]
          by_cases hw2 : w₂ = (fun _ => false)
          · subst hw2; simp [hy2]
          · have hket0 : r4_ket0Anc a w₂ = 0 := by simp [r4_ket0Anc, hw2]
            simp [hket0]
      · rw [if_neg hy1]
        conv_rhs => rw [if_neg (fun h => hy1 h.2.1)]
        simp
    · conv_rhs => rw [if_neg (fun h => hw1 h.1)]
      refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun w₂ _ => ?_
      have hket0 : r4_ket0Anc a w₁ = 0 := by simp [r4_ket0Anc, hw1]
      simp [hket0]
  simp_rw [h1]
  by_cases hy1 : (fun r => y₁ (Fin.natAdd 4 r)) = (fun _ => false)
  · by_cases hy2 : (fun r => y₂ (Fin.natAdd 4 r)) = (fun _ => false)
    · simp only [hy1, hy2, and_self, and_true, r4_ket0Anc, ↓reduceIte, star_one, mul_one]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single (fun _ : Fin a => false)]
      · simp
      · intro w₁ _ hw₁; simp [hw₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hy2, r4_ket0Anc]
  · simp [hy1, r4_ket0Anc]

private theorem r4_phaseHalving_wrapper
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    {N m_ref : ℕ} (emb : Fin (4 + a_P) ↪ Fin N) (θ : ℝ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (h0 : r4_HasPureWire (emb 0) (resourceVec θ) σ)
    (h2 : r4_HasPureWire (emb 2) plusVec σ)
    (h3 : r4_HasPureWire (emb 3) (basisVec false) σ)
    (hscr : ∀ r : Fin a_P, r4_HasPureWire (emb (Fin.natAdd 4 r)) (basisVec false) σ) :
    r4_traceAndSetAll a_P (fun r => emb (Fin.natAdd 4 r)) (basisVec false)
      ((r4_liftAdaptiveUniv emb (P.run θ)).channelRef m_ref σ) =
    r4_unitConj (r4_rotOnWire θ (emb 1))
      (r4_traceAndSetWire (emb 2) (resourceVec θ) σ) := by
  let E := r4_idxEquiv m_ref emb
  let M_ref := r4_refCard m_ref emb
  let emb_c : Fin 4 ↪ Fin (4 + a_P) := ⟨Fin.castAdd a_P, Fin.castAdd_injective 4 a_P⟩
  let emb4 : Fin 4 ↪ Fin N := emb_c.trans emb
  have hsub_inj : ∀ A B : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ,
      A.submatrix E.symm E.symm = B.submatrix E.symm E.symm → A = B := by
    intro A B h
    ext p₁ p₂
    have h' := congrFun (congrFun h (E p₁)) (E p₂)
    simpa [E, Matrix.submatrix_apply] using h'
  apply hsub_inj
  rw [r4_traceAndSetAll_submatrix emb a_P (Fin.natAdd 4) (basisVec false),
    r4_liftAdaptiveUniv_channelRef_submatrix]
  rw [r4_traceAndSetAll_natAdd_eq]
  let τ : Matrix (Fin M_ref × Qubits (4 + a_P)) (Fin M_ref × Qubits (4 + a_P)) ℂ :=
    σ.submatrix E.symm E.symm
  have hτ_scr : ∀ r : Fin a_P, r4_HasPureWire (Fin.natAdd 4 r) (basisVec false) τ := by
    intro r
    dsimp only [τ, r4_HasPureWire]
    rw [← r4_traceAndSetWire_submatrix emb (Fin.natAdd 4 r) (basisVec false) σ, hscr r]
  have hτ_eq : τ = r4_tensorAncVec (r4_ket0Anc a_P) (r4_partialTraceAnc τ) := by
    rw [← r4_traceAndSetAll_natAdd_eq]
    exact (r4_traceAndSetAll_of_hasPureWire a_P (Fin.natAdd 4) (basisVec false) τ hτ_scr).symm
  let ρ₄ : Matrix (Fin M_ref × Qubits 4) (Fin M_ref × Qubits 4) ℂ := r4_partialTraceAnc τ
  have hρ4_3 : r4_HasPureWire (3 : Fin 4) (basisVec false) ρ₄ := by
    refine r4_partialTraceAnc_hasPureWire_last a_P τ ?_
    dsimp only [τ, r4_HasPureWire]
    have h3_eq : Fin.castAdd a_P (3 : Fin 4) = (3 : Fin (4 + a_P)) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + a_P)])
    rw [h3_eq, ← r4_traceAndSetWire_submatrix emb 3 (basisVec false) σ, h3]
  let ρ₃ : Matrix (Fin M_ref × Qubits 3) (Fin M_ref × Qubits 3) ℂ :=
    Matrix.of fun p₁ p₂ => ρ₄ (p₁.1, Fin.snoc p₁.2 false) (p₂.1, Fin.snoc p₂.2 false)
  have hzero : zeroLast ρ₃ = ρ₄ := r4_zeroLast_eq_of_hasPureWire ρ₄ hρ4_3
  have hdata_eq : r4_partialTraceAnc ((P.run θ).channelRef M_ref τ) =
      r4_unitConj (phaseHalving θ).unitary ρ₄ := by
    calc r4_partialTraceAnc ((P.run θ).channelRef M_ref τ)
        = r4_partialTraceAnc ((P.run θ).channelRef M_ref (r4_tensorAncVec (r4_ket0Anc a_P) (zeroLast ρ₃))) := by
            rw [hτ_eq, hzero]
      _ = AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) M_ref (zeroLast ρ₃) :=
            (r4s1_dataChannelRef_eq (P.run θ) M_ref (zeroLast ρ₃)).symm
      _ = (asAdaptive (phaseHalving θ)).channelRef M_ref (zeroLast ρ₃) :=
            hP_eq θ M_ref ρ₃
      _ = r4_unitConj (phaseHalving θ).unitary ρ₄ := by
            rw [hzero]
            change (r4_prependCircuit (phaseHalving θ) .done).channelRef M_ref ρ₄ = _
            rw [r4s2_channelRef_prependCircuit]
            simp [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  rw [hdata_eq, r4_tensorAncVec_ket0_unitConj_embedOp, ← hτ_eq]
  change (r4_unitConj (embedOp (phaseHalving θ).unitary emb_c) (σ.submatrix E.symm E.symm)) = _
  rw [← r4_unitConj_embedOp_submatrix emb_c emb (phaseHalving θ).unitary σ]
  have hemb4_0 : emb4 0 = emb 0 := rfl
  have hemb4_1 : emb4 1 = emb 1 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 1 < 4 + a_P)]))
  have hemb4_2 : emb4 2 = emb 2 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 2 < 4 + a_P)]))
  have hemb4_3 : emb4 3 = emb 3 :=
    congrArg emb (Fin.ext (by dsimp [emb_c]; simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + a_P)]))
  have h_ph := r4s2_phaseHalving_on_embed4 N m_ref emb4 θ σ
    (by rw [hemb4_0]; exact h0)
    (by rw [hemb4_2]; exact h2)
    (by rw [hemb4_3]; exact h3)
  rw [hemb4_1, hemb4_2] at h_ph
  rw [h_ph]

private noncomputable def r4_inlineQuery {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N) :
    AdaptiveCircuit CliffordTS N :=
  match Q with
  | .stop => cont c bank
  | .gate g rest =>
      .gate ⟨g.gate, g.mem, g.wires.trans emb⟩ (r4_inlineQuery rest emb oracleFn c bank cont)
  | .oracle w rest =>
      oracleFn (emb w) c bank (fun c' bank' => r4_inlineQuery rest emb oracleFn c' bank' cont)
  | .measure w rest =>
      .measure (emb w) (fun b => r4_inlineQuery (rest b) emb oracleFn c bank cont)

open Classical in
private theorem r4_inlineQuery_budget0_maxCountIn {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N) :
    ∀ (t : ℕ), Q.budget 0 t →
      (r4_inlineQuery Q emb oracleFn c bank cont).maxCountIn {tGate} ≤
        t + (cont c bank).maxCountIn {tGate} := by
  induction Q with
  | stop =>
      intro t _
      simp [r4_inlineQuery]
  | gate g rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxCountIn]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hmem : g.gate ∈ ({tGate} : Set Gate) := hg
        rw [if_pos hmem]
        have hih := ih (t - 1) hbud.2
        omega
      · rw [if_neg hg] at hbud
        have hnmem : g.gate ∉ ({tGate} : Set Gate) := hg
        rw [if_neg hnmem]
        have hih := ih t hbud
        omega
  | oracle w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      exact False.elim (Nat.not_lt_zero 0 hbud.1)
  | measure w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxCountIn]
      exact max_le (ih false t (hbud false)) (ih true t (hbud true))

private theorem r4_inlineQuery_budget0_maxGates {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N) :
    ∀ (t : ℕ), Q.budget 0 t →
      (r4_inlineQuery Q emb oracleFn c bank cont).maxGates ≤
        r4_hqMaxSteps Q + (cont c bank).maxGates := by
  induction Q with
  | stop =>
      intro t _
      simp [r4_inlineQuery, r4_hqMaxSteps]
  | gate g rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxGates, r4_hqMaxSteps]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hih := ih (t - 1) hbud.2
        omega
      · rw [if_neg hg] at hbud
        have hih := ih t hbud
        omega
  | oracle w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      exact False.elim (Nat.not_lt_zero 0 hbud.1)
  | measure w rest ih =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxGates, r4_hqMaxSteps]
      exact max_le (le_trans (ih false t (hbud false)) (by omega))
        (le_trans (ih true t (hbud true)) (by omega))

private theorem r4_inlineQuery_budget0_channelRef {k N m_ref : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (θ : ℝ) :
    ∀ (t : ℕ), Q.budget 0 t →
      ∀ (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      (r4_inlineQuery Q emb oracleFn c bank cont).channelRef m_ref σ =
        (cont c bank).channelRef m_ref
          ((r4_liftAdaptiveUniv emb (Q.run θ)).channelRef m_ref σ) := by
  induction Q with
  | stop =>
      intro t _ σ
      simp [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv,
        AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  | gate g rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv]
      rw [r4s2_channelRef_gate, r4s2_channelRef_gate]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        exact ih (t - 1) hbud.2 _
      · rw [if_neg hg] at hbud
        exact ih t hbud _
  | oracle w rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      exact False.elim (Nat.not_lt_zero 0 hbud.1)
  | measure w rest ih =>
      intro t hbud σ
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv]
      rw [r4s2_channelRef_measure, r4s2_channelRef_measure, r4s1_channelRef_add]
      rw [ih false t (hbud false), ih true t (hbud true)]

private theorem r4_inlineQuery_budget1_maxCountIn {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (pot : ℕ → Bank → ℕ)
    (horac : ∀ w (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N) (T_rem : ℕ),
      (∀ c' b', (k₀ c' b').maxCountIn {tGate} ≤ T_rem + pot c' b') →
      (oracleFn w c bank k₀).maxCountIn {tGate} ≤ T_rem + pot c bank) :
    ∀ (t : ℕ) (T_rem : ℕ), Q.budget 1 t →
      (∀ c' b', (cont c' b').maxCountIn {tGate} ≤ T_rem + pot c' b') →
      (r4_inlineQuery Q emb oracleFn c bank cont).maxCountIn {tGate} ≤
        t + T_rem + pot c bank := by
  induction Q with
  | stop =>
      intro t _ hbud _
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxCountIn]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hmem : g.gate ∈ ({tGate} : Set Gate) := hg
        rw [if_pos hmem]
        have hih := ih (t - 1) T_rem hbud.2 hcont
        omega
      · rw [if_neg hg] at hbud
        have hnmem : g.gate ∉ ({tGate} : Set Gate) := hg
        rw [if_neg hnmem]
        have hih := ih t T_rem hbud hcont
        omega
  | oracle w rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery]
      have hk0 : ∀ c' b', (r4_inlineQuery rest emb oracleFn c' b' cont).maxCountIn {tGate} ≤
          (t + T_rem) + pot c' b' := by
        intro c' b'
        have h0 := r4_inlineQuery_budget0_maxCountIn rest emb oracleFn c' b' cont t hbud.2
        have hc := hcont c' b'
        omega
      exact horac (emb w) _ (t + T_rem) hk0
  | measure w rest ih =>
      intro t T_rem hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxCountIn]
      exact max_le (ih false t T_rem (hbud false) hcont) (ih true t T_rem (hbud true) hcont)

private theorem r4_inlineQuery_budget1_maxGates {k N : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (bound : ℕ → Bank → ℕ) (extraG : ℕ)
    (horac : ∀ w (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N) (shift : ℕ),
      (∀ c' b', (k₀ c' b').maxGates ≤ shift + bound c' b') →
      (oracleFn w c bank k₀).maxGates ≤ shift + bound c bank + extraG) :
    ∀ (t : ℕ) (shift : ℕ), Q.budget 1 t →
      (∀ c' b', (cont c' b').maxGates ≤ shift + bound c' b') →
      (r4_inlineQuery Q emb oracleFn c bank cont).maxGates ≤
        r4_hqMaxSteps Q + shift + bound c bank + extraG := by
  induction Q with
  | stop =>
      intro t _ hbud _
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t shift hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxGates, r4_hqMaxSteps]
      by_cases hg : g.gate = tGate
      · rw [if_pos hg] at hbud
        have hih := ih (t - 1) shift hbud.2 hcont
        omega
      · rw [if_neg hg] at hbud
        have hih := ih t shift hbud hcont
        omega
  | oracle w rest ih =>
      intro t shift hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, r4_hqMaxSteps]
      have hk0 : ∀ c' b', (r4_inlineQuery rest emb oracleFn c' b' cont).maxGates ≤
          (r4_hqMaxSteps rest + shift) + bound c' b' := by
        intro c' b'
        have h0 := r4_inlineQuery_budget0_maxGates rest emb oracleFn c' b' cont t hbud.2
        have hc := hcont c' b'
        omega
      have hres := horac (emb w) _ (r4_hqMaxSteps rest + shift) hk0
      omega
  | measure w rest ih =>
      intro t shift hbud hcont
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, AdaptiveCircuit.maxGates, r4_hqMaxSteps]
      exact max_le (le_trans (ih false t shift (hbud false) hcont) (by omega))
        (le_trans (ih true t shift (hbud true) hcont) (by omega))

private lemma r4_sync_comm_liftAdaptiveUniv {k N m_ref : ℕ} (emb : Fin k ↪ Fin N)
    (sync : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
      Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (hadd : ∀ X Y, sync (X + Y) = sync X + sync Y)
    (hgate : ∀ {r : ℕ} (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin k) X,
      sync (r4_unitConj (embedOp M (w.trans emb)) X) =
        r4_unitConj (embedOp M (w.trans emb)) (sync X))
    (hproj : ∀ (q : Fin k) (b : Bool) X,
      sync (r4_unitConj (AdaptiveCircuit.proj (emb q) b) X) =
        r4_unitConj (AdaptiveCircuit.proj (emb q) b) (sync X))
    (B : AdaptiveCircuit Set.univ k)
    (X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    (r4_liftAdaptiveUniv emb B).channelRef m_ref (sync X) =
      sync ((r4_liftAdaptiveUniv emb B).channelRef m_ref X) := by
  induction B generalizing X with
  | done => simp [r4_liftAdaptiveUniv, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  | gate g next ih =>
      dsimp only [r4_liftAdaptiveUniv]
      rw [r4s2_channelRef_gate, r4s2_channelRef_gate, ← hgate g.gate.mat g.wires X]
      exact ih _
  | measure q next ih =>
      dsimp only [r4_liftAdaptiveUniv]
      rw [r4s2_channelRef_measure, r4s2_channelRef_measure]
      rw [← hproj q false X, ← hproj q true X, ih false _, ih true _, ← hadd]

private lemma r4_isDensityOperator_convex_comb {ι : Type} [Fintype ι] [DecidableEq ι]
    {pf pt : ℝ} (hpf : 0 ≤ pf) (hpt : 0 ≤ pt) (hpft : pf + pt = 1)
    {σf σt : Matrix ι ι ℂ}
    (hσf : WildeQIT.IsDensityOperator σf) (hσt : WildeQIT.IsDensityOperator σt) :
    WildeQIT.IsDensityOperator ((pf : ℂ) • σf + (pt : ℂ) • σt) := by
  refine ⟨?_, ?_⟩
  · have hpfC : (0 : ℂ) ≤ (pf : ℂ) := Complex.nonneg_iff.mpr ⟨hpf, rfl⟩
    have hptC : (0 : ℂ) ≤ (pt : ℂ) := Complex.nonneg_iff.mpr ⟨hpt, rfl⟩
    exact (hσf.1.smul hpfC).add (hσt.1.smul hptC)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, hσf.2, hσt.2, mul_one, mul_one, ← Complex.ofReal_add, hpft,
      Complex.ofReal_one]

private lemma r4_list_map_sum_add {α M : Type*} [AddCommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      abel_nf

private lemma r4_list_sum_map_smul {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (l : List α) (c : ℂ) (f : α → M) :
    c • (l.map f).sum = (l.map fun x => c • f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

open Classical in
private theorem r4_inlineQuery_budget1_decomp {k N m_ref : ℕ} {Bank : Type}
    (Q : HalvingQuery k) (emb : Fin k ↪ Fin N)
    (oracleFn : Fin N → ℕ → Bank → (ℕ → Bank → AdaptiveCircuit CliffordTS N) → AdaptiveCircuit CliffordTS N)
    (c : ℕ) (bank : Bank) (cont : ℕ → Bank → AdaptiveCircuit CliffordTS N)
    (θ : ℝ)
    (p_abort : ℝ) (D : List (ℝ × ℕ × Bank))
    (sync : Bank → Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ →
      Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (hsync_add : ∀ b' X Y, sync b' (X + Y) = sync b' X + sync b' Y)
    (hsync_smul : ∀ b' (a : ℂ) X, sync b' (a • X) = a • sync b' X)
    (hsync_gate : ∀ b' {r : ℕ} (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin k) X,
      sync b' (r4_unitConj (embedOp M (w.trans emb)) X) =
        r4_unitConj (embedOp M (w.trans emb)) (sync b' X))
    (hsync_proj : ∀ b' (q : Fin k) (b : Bool) X,
      sync b' (r4_unitConj (AdaptiveCircuit.proj (emb q) b) X) =
        r4_unitConj (AdaptiveCircuit.proj (emb q) b) (sync b' X))
    (Inv : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ → Prop)
    (hInv_gate : ∀ (g : GateApp CliffordTS k) X, Inv X →
      Inv (r4_unitConj (embedOp g.gate.mat (g.wires.trans emb)) X))
    (hInv_proj : ∀ (q : Fin k) (b : Bool) (p : ℝ) X Y,
      p ≠ 0 → Inv X → r4_unitConj (AdaptiveCircuit.proj (emb q) b) X = (p : ℂ) • Y → Inv Y)
    (horac : ∀ (w : Fin k) (k₀ : ℕ → Bank → AdaptiveCircuit CliffordTS N)
      (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
      WildeQIT.IsDensityOperator σ → Inv σ →
      ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
        (oracleFn (emb w) c bank k₀).channelRef m_ref σ =
          (p_abort : ℂ) • σ_err +
            (D.map fun e => (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
              (r4_unitConj (r4_rotOnWire (2 * θ) (emb w)) (sync e.2.2 σ))).sum) :
    ∀ (t : ℕ), Q.budget 1 t →
      ∀ (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        WildeQIT.IsDensityOperator σ → Inv σ →
        ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
          (r4_inlineQuery Q emb oracleFn c bank cont).channelRef m_ref σ =
            (p_abort : ℂ) • σ_err +
              (D.map fun e => (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                (sync e.2.2 ((r4_liftAdaptiveUniv emb (Q.run θ)).channelRef m_ref σ))).sum := by
  induction Q with
  | stop =>
      intro t hbud
      dsimp only [HalvingQuery.budget] at hbud
      omega
  | gate g rest ih =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv]
      rw [r4s2_channelRef_gate, r4s2_channelRef_gate]
      have hU : embedOp g.gate.mat (g.wires.trans emb) ∈ Matrix.unitaryGroup (Qubits N) ℂ :=
        r4s1_embedOp_isUnitary (r4s1_cliffordTS_isUnitary g.gate g.mem) (g.wires.trans emb)
      let σ' := r4_unitConj (embedOp g.gate.mat (g.wires.trans emb)) σ
      have hσ' : WildeQIT.IsDensityOperator σ' := r4s2_unitConj_isDensityOperator hU hσ
      have hInv' : Inv σ' := hInv_gate g σ hInv
      have ht' : rest.budget 1 (if g.gate = tGate then t - 1 else t) := by
        by_cases hg : g.gate = tGate
        · rw [if_pos hg] at hbud ⊢; exact hbud.2
        · rw [if_neg hg] at hbud ⊢; exact hbud
      exact ih _ ht' σ' hσ' hInv'
  | oracle w rest _ =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv]
      obtain ⟨σ_err, hσ_err, hdec⟩ :=
        horac w (fun c' bank' => r4_inlineQuery rest emb oracleFn c' bank' cont) σ hσ hInv
      refine ⟨σ_err, hσ_err, ?_⟩
      rw [hdec]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      congr 1
      rw [r4_inlineQuery_budget0_channelRef rest emb oracleFn e.2.1 e.2.2 cont θ t hbud.2]
      rw [r4s2_channelRef_gate]
      congr 1
      have hcomm := r4_sync_comm_liftAdaptiveUniv emb (sync e.2.2) (hsync_add e.2.2)
        (hsync_gate e.2.2) (hsync_proj e.2.2) (rest.run θ)
        (r4_unitConj (r4_rotOnWire (2 * θ) (emb w)) σ)
      have hgate_rot :
          r4_unitConj (embedOp (app1 (rot (2 * θ)) (Set.mem_univ _) w).gate.mat
            ((app1 (rot (2 * θ)) (Set.mem_univ _) w).wires.trans emb)) σ =
          r4_unitConj (r4_rotOnWire (2 * θ) (emb w)) σ := rfl
      rw [hgate_rot, ← hcomm]
      congr 1
      exact (hsync_gate e.2.2 (r := 1) (Gate.ofMatrix1 (rot (2 * θ))).mat
        ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩ σ).symm
  | measure w rest ih =>
      intro t hbud σ hσ hInv
      dsimp only [HalvingQuery.budget] at hbud
      dsimp only [r4_inlineQuery, HalvingQuery.run, r4_liftAdaptiveUniv]
      rcases r4s1_proj_decomp_density (emb w) hσ with
        ⟨pf, pt, σf, σt, hpf0, hpt0, hpft, hσf, hσt, hdecf, hdect⟩
      change r4_unitConj (AdaptiveCircuit.proj (emb w) false) σ = (pf : ℂ) • σf at hdecf
      change r4_unitConj (AdaptiveCircuit.proj (emb w) true) σ = (pt : ℂ) • σt at hdect
      have hbr : ∀ (b : Bool) (p : ℝ) (σb : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
          WildeQIT.IsDensityOperator σb →
          r4_unitConj (AdaptiveCircuit.proj (emb w) b) σ = (p : ℂ) • σb →
          ∃ σ_err_b, WildeQIT.IsDensityOperator σ_err_b ∧
            (r4_inlineQuery (rest b) emb oracleFn c bank cont).channelRef m_ref ((p : ℂ) • σb) =
              (p : ℂ) • ((p_abort : ℂ) • σ_err_b +
                (D.map fun e => (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                  (sync e.2.2 ((r4_liftAdaptiveUniv emb ((rest b).run θ)).channelRef m_ref σb))).sum) := by
        intro b p σb hσb hdecb
        by_cases hp0 : p = 0
        · refine ⟨σ, hσ, ?_⟩
          rw [hp0]
          simp [AdaptiveCircuit.channelRef]
        · have hInvb : Inv σb := hInv_proj w b p σ σb hp0 hInv hdecb
          obtain ⟨σ_err_b, hσ_err_b, hih⟩ := ih b t (hbud b) σb hσb hInvb
          refine ⟨σ_err_b, hσ_err_b, ?_⟩
          rw [r4s2_channelRef_smul, hih]
      obtain ⟨σ_err_f, hσ_err_f, hres_f⟩ := hbr false pf σf hσf hdecf
      obtain ⟨σ_err_t, hσ_err_t, hres_t⟩ := hbr true pt σt hσt hdect
      refine ⟨(pf : ℂ) • σ_err_f + (pt : ℂ) • σ_err_t,
        r4_isDensityOperator_convex_comb hpf0 hpt0 hpft hσ_err_f hσ_err_t, ?_⟩
      rw [r4s2_channelRef_measure, hdecf, hdect, hres_f, hres_t]
      rw [smul_add, smul_add, smul_comm (pf : ℂ) (p_abort : ℂ) σ_err_f,
        smul_comm (pt : ℂ) (p_abort : ℂ) σ_err_t,
        r4_list_sum_map_smul, r4_list_sum_map_smul]
      have hadd_main :
          ((p_abort : ℂ) • ((pf : ℂ) • σ_err_f) +
            (D.map fun e => (pf : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r4_liftAdaptiveUniv emb ((rest false).run θ)).channelRef m_ref σf)))).sum) +
          ((p_abort : ℂ) • ((pt : ℂ) • σ_err_t) +
            (D.map fun e => (pt : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r4_liftAdaptiveUniv emb ((rest true).run θ)).channelRef m_ref σt)))).sum) =
          (p_abort : ℂ) • ((pf : ℂ) • σ_err_f + (pt : ℂ) • σ_err_t) +
            ((D.map fun e => (pf : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r4_liftAdaptiveUniv emb ((rest false).run θ)).channelRef m_ref σf)))).sum +
             (D.map fun e => (pt : ℂ) • ((e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
              (sync e.2.2 ((r4_liftAdaptiveUniv emb ((rest true).run θ)).channelRef m_ref σt)))).sum) := by
        rw [smul_add]
        abel
      rw [hadd_main, r4_list_map_sum_add]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      rw [smul_comm (pf : ℂ) (e.1 : ℂ), smul_comm (pt : ℂ) (e.1 : ℂ), ← smul_add]
      congr 1
      rw [← r4s2_channelRef_smul, ← r4s2_channelRef_smul, ← r4s1_channelRef_add,
        ← hsync_smul, ← hsync_smul, ← hsync_add,
        ← r4s2_channelRef_smul, ← r4s2_channelRef_smul,
        ← hdecf, ← hdect]
      congr 2
      symm
      exact r4s2_channelRef_measure (emb w) (fun b => r4_liftAdaptiveUniv emb ((rest b).run θ)) m_ref σ

end Remark4Step4Halving

section Remark4Step5Compile

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

private def r4_toCliffordTS {k : ℕ} (c : Circuit CliffordT k) : Circuit CliffordTS k :=
  c.map fun g => ⟨g.gate, Or.inl g.mem, g.wires⟩

private theorem r4_toCliffordTS_size {k : ℕ} (c : Circuit CliffordT k) :
    (r4_toCliffordTS c).size = c.size :=
  List.length_map _

private theorem r4_toCliffordTS_unitary {k : ℕ} (c : Circuit CliffordT k) :
    (r4_toCliffordTS c).unitary = c.unitary := by
  induction c with
  | nil => simp [r4_toCliffordTS, r4s1_unitary_nil]
  | cons g gs ih =>
      simp only [r4_toCliffordTS, List.map_cons, r4s1_unitary_cons]
      rw [← r4_toCliffordTS, ih]

private def r4_copy1Emb (d a_raw a_P : ℕ) :
    Fin (d + a_raw) ↪ Fin ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) :=
  ⟨Fin.castAdd ((d + a_raw) + d * (1 + a_P)), Fin.castAdd_injective _ _⟩

private def r4_copy2Emb (d a_raw a_P : ℕ) :
    Fin (d + a_raw) ↪ Fin ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) :=
  ⟨fun i => Fin.natAdd (d + a_raw) (Fin.castAdd (d * (1 + a_P)) i), fun _ _ h =>
    Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩

private def r4_scratchEmb (d a_raw a_P : ℕ) :
    Fin (d * (1 + a_P)) ↪ Fin ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) :=
  ⟨fun i => Fin.natAdd (d + a_raw) (Fin.natAdd (d + a_raw) i), fun _ _ h =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩

@[simp] private lemma r4_copy1Emb_apply (d a_raw a_P : ℕ) (i : Fin (d + a_raw)) :
    r4_copy1Emb d a_raw a_P i = Fin.castAdd ((d + a_raw) + d * (1 + a_P)) i := rfl

@[simp] private lemma r4_copy2Emb_apply (d a_raw a_P : ℕ) (i : Fin (d + a_raw)) :
    r4_copy2Emb d a_raw a_P i = Fin.natAdd (d + a_raw) (Fin.castAdd (d * (1 + a_P)) i) := rfl

@[simp] private lemma r4_scratchEmb_apply (d a_raw a_P : ℕ) (k : Fin (d * (1 + a_P))) :
    r4_scratchEmb d a_raw a_P k = Fin.natAdd (d + a_raw) (Fin.natAdd (d + a_raw) k) := rfl

@[simp] private lemma r4_copy1Emb_val (d a_raw a_P : ℕ) (i : Fin (d + a_raw)) :
    (r4_copy1Emb d a_raw a_P i).val = i.val := rfl

@[simp] private lemma r4_copy2Emb_val (d a_raw a_P : ℕ) (i : Fin (d + a_raw)) :
    (r4_copy2Emb d a_raw a_P i).val = (d + a_raw) + i.val := rfl

@[simp] private lemma r4_scratchEmb_val (d a_raw a_P : ℕ) (k : Fin (d * (1 + a_P))) :
    (r4_scratchEmb d a_raw a_P k).val = (d + a_raw) + (d + a_raw) + k.val := by
  change (d + a_raw) + ((d + a_raw) + k.val) = (d + a_raw) + (d + a_raw) + k.val
  omega

private noncomputable def r4_cPrep {d a_raw a_P : ℕ} (U_raw : Circuit CliffordT (d + a_raw)) :
    Circuit CliffordTS ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) :=
  r4_liftCircuit (r4_copy1Emb d a_raw a_P) (r4_toCliffordTS U_raw) ++
    r4_liftCircuit (r4_copy2Emb d a_raw a_P) (r4_toCliffordTS U_raw)

private theorem r4_cPrep_size {d a_raw a_P : ℕ} (U_raw : Circuit CliffordT (d + a_raw)) :
    (r4_cPrep (a_P := a_P) U_raw).size = 2 * U_raw.size := by
  simp only [r4_cPrep, Circuit.size, List.length_append, r4_liftCircuit, r4_toCliffordTS,
    List.length_map]
  omega

private noncomputable def r4_gradBankVec (d a_raw a_P : ℕ) :
    Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) → ℂ :=
  fun z =>
    (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy1Emb d a_raw a_P) *
      (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy2Emb d a_raw a_P) *
      r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P)

private noncomputable def r4_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k) :
    Qubits N :=
  fun a => if h : ∃ i : Fin k, w i = a then z (Classical.choose h) else y a

private lemma r4_patchWires_apply_w {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k)
    (i : Fin k) : r4_patchWires w y z (w i) = z i := by
  have h : ∃ i' : Fin k, w i' = w i := ⟨i, rfl⟩
  simp only [r4_patchWires, h, ↓reduceDIte]
  exact congrArg z (w.injective (Classical.choose_spec h))

private lemma r4_patchWires_apply_not_mem {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) {a : Fin N} (ha : a ∉ Set.range w) :
    r4_patchWires w y z a = y a := by
  have hnot : ¬ ∃ i : Fin k, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
  simp [r4_patchWires, hnot]

private lemma r4_sum_embedOp_mul {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (y : Qubits N) (f : Qubits N → ℂ) :
    (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ z : Qubits k, M (y ∘ w) z * f (r4_patchWires w y z) := by
  have hfilt : (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ x ∈ Finset.univ.filter (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        M (y ∘ w) (x ∘ w) * f x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Qubits N => ¬ ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        embedOp M w y x * f x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [embedOp, Matrix.of_apply]
      rw [if_neg hx, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only [embedOp, Matrix.of_apply]
    rw [if_pos hx]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ => x ∘ w)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext a
      by_cases ha : a ∈ Set.range w
      · rcases ha with ⟨i, rfl⟩; exact congrFun h i
      · exact (hx₁ a ha).symm.trans (hx₂ a ha))
    (fun z _ => by
      refine ⟨r4_patchWires w y z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        exact (r4_patchWires_apply_not_mem w y z ha).symm
      · funext i
        exact r4_patchWires_apply_w w y z i)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpx : r4_patchWires w y (x ∘ w) = x := by
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact r4_patchWires_apply_w w y (x ∘ w) i
        · rw [r4_patchWires_apply_not_mem w y _ ha, hx a ha]
      rw [hpx])

private theorem r4_embedOp_mulVec_factor {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N)
    (g : Qubits k → ℂ) (h : Qubits N → ℂ)
    (hh : ∀ x y : Qubits N, (∀ a : Fin N, a ∉ Set.range w → x a = y a) → h x = h y)
    (y : Qubits N) :
    (embedOp M w).mulVec (fun x => g (x ∘ w) * h x) y = (M.mulVec g) (y ∘ w) * h y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [r4_sum_embedOp_mul M w y (fun x => g (x ∘ w) * h x)]
  have hcomp : ∀ z : Qubits k, r4_patchWires w y z ∘ w = z := fun z =>
    funext fun i => r4_patchWires_apply_w w y z i
  have hh' : ∀ z : Qubits k, h (r4_patchWires w y z) = h y := fun z =>
    hh _ y (fun a ha => r4_patchWires_apply_not_mem w y z ha)
  simp_rw [hcomp, hh', ← mul_assoc]
  rw [← Finset.sum_mul]

private theorem r4_ket0Anc_eq_prod (d a_raw a_P : ℕ)
    (z : Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P)))) :
    r4_ket0Anc ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) z =
      r4_ket0Anc (d + a_raw) (z ∘ r4_copy1Emb d a_raw a_P) *
        r4_ket0Anc (d + a_raw) (z ∘ r4_copy2Emb d a_raw a_P) *
        r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P) := by
  simp only [r4_ket0Anc]
  by_cases hz : z = fun _ => false
  · subst hz; simp
  · rw [if_neg hz]
    have hnot : ∃ q, z q ≠ false := by
      by_contra hall; push_neg at hall; exact hz (funext hall)
    rcases hnot with ⟨q, hq⟩
    have hq_case : q ∈ Set.range (r4_copy1Emb d a_raw a_P) ∨
        q ∈ Set.range (r4_copy2Emb d a_raw a_P) ∨
        q ∈ Set.range (r4_scratchEmb d a_raw a_P) := by
      induction q using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right j =>
          induction j using Fin.addCases with
          | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
          | right k => exact Or.inr (Or.inr ⟨k, rfl⟩)
    rcases hq_case with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hne : z ∘ r4_copy1Emb d a_raw a_P ≠ fun _ => false :=
        fun h => hq (congrFun h i)
      rw [if_neg hne]; simp
    · have hne : z ∘ r4_copy2Emb d a_raw a_P ≠ fun _ => false :=
        fun h => hq (congrFun h i)
      rw [if_neg hne]; simp
    · have hne : z ∘ r4_scratchEmb d a_raw a_P ≠ fun _ => false :=
        fun h => hq (congrFun h k)
      rw [if_neg hne]; simp

private def r4_bankSplitEquiv (d a_raw a_P : ℕ) :
    Qubits (d + a_raw) × Qubits (d + a_raw) × Qubits (d * (1 + a_P)) ≃
      Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) where
  toFun p := Fin.append p.1 (Fin.append p.2.1 p.2.2)
  invFun z := (z ∘ r4_copy1Emb d a_raw a_P, z ∘ r4_copy2Emb d a_raw a_P,
    z ∘ r4_scratchEmb d a_raw a_P)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [Function.comp_apply, r4_copy1Emb_apply, Fin.append_left]
    · funext i
      simp only [Function.comp_apply, r4_copy2Emb_apply, Fin.append_right, Fin.append_left]
    · funext k
      simp only [Function.comp_apply, r4_scratchEmb_apply, Fin.append_right]
  right_inv z := by
    funext q
    induction q using Fin.addCases with
    | left i =>
        simp only [Fin.append_left, Function.comp_apply, r4_copy1Emb_apply]
    | right j =>
        induction j using Fin.addCases with
        | left i =>
            simp only [Fin.append_right, Fin.append_left, Function.comp_apply, r4_copy2Emb_apply]
        | right k =>
            simp only [Fin.append_right, Function.comp_apply, r4_scratchEmb_apply]

private theorem r4_padZero_eq_prod {d : ℕ} (a_raw : ℕ) (u : Qubits (d + a_raw)) :
    (padZero a_raw (gradState d)).ofLp u =
      (∏ j : Fin d, resourceVec (Real.pi / 2 ^ j.1) (u (Fin.castAdd a_raw j))) *
        (∏ k : Fin a_raw, basisVec false (u (Fin.natAdd d k))) := by
  simp only [padZero, gradState]
  congr 1
  by_cases h : ∀ k : Fin a_raw, u (Fin.natAdd d k) = false
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one fun k _ => by simp [basisVec, h k]
  · rw [if_neg h]
    push_neg at h
    rcases h with ⟨k, hk⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [basisVec, hk])

private theorem r4_norm_sq_padZero_gradState (d a_raw : ℕ) :
    (∑ u : Qubits (d + a_raw), ‖(padZero a_raw (gradState d)).ofLp u‖ ^ 2) = 1 := by
  have heq : (∑ u : Qubits (d + a_raw), ‖(padZero a_raw (gradState d)).ofLp u‖ ^ 2) =
      ∑ u : Qubits (d + a_raw), ∏ q : Fin (d + a_raw),
        (Fin.addCases (motive := fun _ => Bool → ℝ)
          (fun j b => ‖resourceVec (Real.pi / 2 ^ j.1) b‖ ^ 2)
          (fun _ b => ‖basisVec false b‖ ^ 2)) q (u q) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [r4_padZero_eq_prod, norm_mul, mul_pow, norm_prod, norm_prod,
      ← Finset.prod_pow, ← Finset.prod_pow, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only; rw [Fin.addCases_left]
    · refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only; rw [Fin.addCases_right]
  rw [heq, ← Fintype.prod_sum]
  refine Finset.prod_eq_one fun q _ => ?_
  induction q using Fin.addCases with
  | left j =>
      simp only [Fin.addCases_left, Fintype.sum_bool, add_comm]
      exact r4s2_norm_sq_resourceVec _
  | right k =>
      simp only [Fin.addCases_right, Fintype.sum_bool, add_comm]
      exact r4s2_norm_sq_basisVec false

private theorem r4_norm_sq_ket0Anc (N : ℕ) :
    (∑ z : Qubits N, ‖r4_ket0Anc N z‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [r4_ket0Anc]
  · intro z _ hz; simp [r4_ket0Anc, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r4_norm_sq_gradBankVec (d a_raw a_P : ℕ) :
    (∑ z : Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))),
      ‖r4_gradBankVec d a_raw a_P z‖ ^ 2) = 1 := by
  rw [← Fintype.sum_equiv (r4_bankSplitEquiv d a_raw a_P)
    (fun p => ‖(padZero a_raw (gradState d)).ofLp p.1 *
      (padZero a_raw (gradState d)).ofLp p.2.1 * r4_ket0Anc (d * (1 + a_P)) p.2.2‖ ^ 2)
    (fun z => ‖r4_gradBankVec d a_raw a_P z‖ ^ 2)
    (fun p => by
      have h1 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_copy1Emb d a_raw a_P = p.1 := by
        funext i; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          r4_copy1Emb_apply, Fin.append_left]
      have h2 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_copy2Emb d a_raw a_P = p.2.1 := by
        funext i; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          r4_copy2Emb_apply, Fin.append_right, Fin.append_left]
      have h3 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_scratchEmb d a_raw a_P = p.2.2 := by
        funext k; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          r4_scratchEmb_apply, Fin.append_right]
      simp [r4_gradBankVec, h1, h2, h3])]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hfac : ∀ p₁ p₂ : Qubits (d + a_raw),
      (∑ p₃ : Qubits (d * (1 + a_P)), ‖(padZero a_raw (gradState d)).ofLp p₁ *
        (padZero a_raw (gradState d)).ofLp p₂ * r4_ket0Anc (d * (1 + a_P)) p₃‖ ^ 2) =
      ‖(padZero a_raw (gradState d)).ofLp p₁‖ ^ 2 *
        ‖(padZero a_raw (gradState d)).ofLp p₂‖ ^ 2 *
        (∑ p₃ : Qubits (d * (1 + a_P)), ‖r4_ket0Anc (d * (1 + a_P)) p₃‖ ^ 2) := by
    intro p₁ p₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp_rw [hfac, r4_norm_sq_ket0Anc, mul_one, ← Finset.mul_sum, ← Finset.sum_mul,
    r4_norm_sq_padZero_gradState, one_mul]

private theorem r4_cPrep_mulVec_and_close {d a_raw a_P : ℕ}
    (U_raw : Circuit CliffordT (d + a_raw)) (φ : ℝ)
    (h_err : ‖act U_raw.unitary (zeroKet (d + a_raw)) -
      Complex.exp ((φ : ℂ) * Complex.I) • padZero a_raw (gradState d)‖ ≤ ((1 : ℝ) / 2) ^ d) :
    let a := (d + a_raw) + ((d + a_raw) + d * (1 + a_P))
    (∑ z : Qubits a, ‖((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z‖ ^ 2) = 1 ∧
    Real.sqrt (∑ z : Qubits a,
      ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
        ((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z -
        r4_gradBankVec d a_raw a_P z‖ ^ 2) ≤ 2 * ((1 : ℝ) / 2) ^ d := by
  let a_copy := d + a_raw
  let a := a_copy + (a_copy + d * (1 + a_P))
  let ψ₁ : Qubits a_copy → ℂ := (act U_raw.unitary (zeroKet a_copy)).ofLp
  have h0_copy : (zeroKet a_copy).ofLp = r4_ket0Anc a_copy := by
    funext z; simp [zeroKet, ket, r4_ket0Anc]
  have hψ₁_eq : ψ₁ = U_raw.unitary.mulVec (r4_ket0Anc a_copy) := by
    dsimp only [ψ₁, act]; rw [h0_copy]
  have hU_unit : U_raw.unitary ∈ Matrix.unitaryGroup (Qubits a_copy) ℂ :=
    r4s1_circuit_unitary_mem_unitary r4s1_cliffordT_isUnitary U_raw
  have hψ₁_norm : (∑ u : Qubits a_copy, ‖ψ₁ u‖ ^ 2) = 1 := by
    have h1 : ‖act U_raw.unitary (zeroKet a_copy)‖ = 1 := by
      rw [act_norm_of_mem_unitaryGroup hU_unit]
      simp [zeroKet, ket]
    have h2 : ‖act U_raw.unitary (zeroKet a_copy)‖ ^ 2 = 1 := by rw [h1, one_pow]
    simpa [ψ₁, EuclideanSpace.norm_sq_eq] using h2
  have hprep_unit : (r4_cPrep (a_P := a_P) U_raw).unitary ∈ Matrix.unitaryGroup (Qubits a) ℂ :=
    r4s1_circuit_unitary_mem_unitary r4s1_cliffordTS_isUnitary (r4_cPrep (a_P := a_P) U_raw)
  have hnorm_prep : (∑ z : Qubits a,
      ‖((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z‖ ^ 2) = 1 := by
    let ψ₀ : EuclideanSpace ℂ (Qubits a) := zeroKet a
    have hψ₀_eq : ψ₀.ofLp = r4_ket0Anc a := by
      funext z; simp [ψ₀, zeroKet, ket, r4_ket0Anc]
    have h1 : ‖act (r4_cPrep (a_P := a_P) U_raw).unitary ψ₀‖ ^ 2 = 1 := by
      rw [act_norm_of_mem_unitaryGroup hprep_unit]
      simp [ψ₀, zeroKet, ket]
    simpa [act, hψ₀_eq, EuclideanSpace.norm_sq_eq] using h1
  have hmulVec_eq : ∀ z : Qubits a,
      ((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z =
        ψ₁ (z ∘ r4_copy1Emb d a_raw a_P) * ψ₁ (z ∘ r4_copy2Emb d a_raw a_P) *
          r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P) := by
    intro z
    have hcu : (r4_cPrep (a_P := a_P) U_raw).unitary =
        embedOp U_raw.unitary (r4_copy2Emb d a_raw a_P) *
          embedOp U_raw.unitary (r4_copy1Emb d a_raw a_P) := by
      dsimp only [r4_cPrep]
      rw [r4s1_unitary_append, r4s1_liftCircuit_unitary, r4s1_liftCircuit_unitary,
        r4_toCliffordTS_unitary]
    rw [hcu, ← Matrix.mulVec_mulVec]
    have hket : r4_ket0Anc a = fun x =>
        r4_ket0Anc a_copy (x ∘ r4_copy1Emb d a_raw a_P) *
          (r4_ket0Anc a_copy (x ∘ r4_copy2Emb d a_raw a_P) *
            r4_ket0Anc (d * (1 + a_P)) (x ∘ r4_scratchEmb d a_raw a_P)) := by
      funext x
      rw [r4_ket0Anc_eq_prod d a_raw a_P x]
      ring
    have hstep1 : ∀ x : Qubits a,
        (embedOp U_raw.unitary (r4_copy1Emb d a_raw a_P)).mulVec (r4_ket0Anc a) x =
          ψ₁ (x ∘ r4_copy1Emb d a_raw a_P) *
            (r4_ket0Anc a_copy (x ∘ r4_copy2Emb d a_raw a_P) *
              r4_ket0Anc (d * (1 + a_P)) (x ∘ r4_scratchEmb d a_raw a_P)) := by
      intro x
      rw [hket, r4_embedOp_mulVec_factor U_raw.unitary (r4_copy1Emb d a_raw a_P) (r4_ket0Anc a_copy)
        (fun w => r4_ket0Anc a_copy (w ∘ r4_copy2Emb d a_raw a_P) *
          r4_ket0Anc (d * (1 + a_P)) (w ∘ r4_scratchEmb d a_raw a_P))
        (fun w₁ w₂ hw => by
          have h2 : w₁ ∘ r4_copy2Emb d a_raw a_P = w₂ ∘ r4_copy2Emb d a_raw a_P := by
            funext i; apply hw
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp only [r4_copy1Emb_val, r4_copy2Emb_val] at hv
            have hjlt := j.2; omega
          have h3 : w₁ ∘ r4_scratchEmb d a_raw a_P = w₂ ∘ r4_scratchEmb d a_raw a_P := by
            funext k; apply hw
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp only [r4_copy1Emb_val, r4_scratchEmb_val] at hv
            have hjlt := j.2; omega
          rw [h2, h3])]
      rw [hψ₁_eq]
    have h1_fun : (embedOp U_raw.unitary (r4_copy1Emb d a_raw a_P)).mulVec (r4_ket0Anc a) =
        fun x => r4_ket0Anc a_copy (x ∘ r4_copy2Emb d a_raw a_P) *
          (ψ₁ (x ∘ r4_copy1Emb d a_raw a_P) *
            r4_ket0Anc (d * (1 + a_P)) (x ∘ r4_scratchEmb d a_raw a_P)) := by
      funext x; rw [hstep1 x]; ring
    rw [h1_fun, r4_embedOp_mulVec_factor U_raw.unitary (r4_copy2Emb d a_raw a_P) (r4_ket0Anc a_copy)
      (fun w => ψ₁ (w ∘ r4_copy1Emb d a_raw a_P) *
        r4_ket0Anc (d * (1 + a_P)) (w ∘ r4_scratchEmb d a_raw a_P))
      (fun w₁ w₂ hw => by
        have h1 : w₁ ∘ r4_copy1Emb d a_raw a_P = w₂ ∘ r4_copy1Emb d a_raw a_P := by
          funext i; apply hw
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [r4_copy1Emb_val, r4_copy2Emb_val] at hv
          have hilt := i.2; omega
        have h3 : w₁ ∘ r4_scratchEmb d a_raw a_P = w₂ ∘ r4_scratchEmb d a_raw a_P := by
          funext k; apply hw
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [r4_copy2Emb_val, r4_scratchEmb_val] at hv
          have hjlt := j.2; omega
        rw [h1, h3])]
    rw [hψ₁_eq]
    ring
  refine ⟨hnorm_prep, ?_⟩
  let phase : ℂ := Complex.exp ((-φ : ℂ) * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := by
    simpa [phase] using Complex.norm_exp_ofReal_mul_I (-φ)
  have hphase_sq : Complex.exp ((-2 * φ : ℂ) * Complex.I) = phase * phase := by
    dsimp [phase]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  let ψ₁' : Qubits a_copy → ℂ := fun u => phase * ψ₁ u
  let χ_id : Qubits a_copy → ℂ := (padZero a_raw (gradState d)).ofLp
  have hdiff_single : Real.sqrt (∑ u : Qubits a_copy, ‖ψ₁' u - χ_id u‖ ^ 2) ≤ ((1 : ℝ) / 2) ^ d := by
    have hmul : ∀ u : Qubits a_copy,
        ψ₁' u - χ_id u = phase * (ψ₁ u - Complex.exp ((φ : ℂ) * Complex.I) * χ_id u) := by
      intro u
      have h1 : phase * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
        dsimp [phase]
        rw [← Complex.exp_add]
        simp
      calc ψ₁' u - χ_id u = phase * ψ₁ u - (phase * Complex.exp ((φ : ℂ) * Complex.I)) * χ_id u := by
            rw [h1, one_mul]
        _ = phase * (ψ₁ u - Complex.exp ((φ : ℂ) * Complex.I) * χ_id u) := by ring
    simp_rw [hmul, norm_mul, hphase_norm, one_mul]
    simpa [EuclideanSpace.norm_eq, ψ₁, χ_id] using h_err
  have hψ₁'_norm : (∑ u : Qubits a_copy, ‖ψ₁' u‖ ^ 2) = 1 := by
    simpa [ψ₁', norm_mul, hphase_norm, one_mul] using hψ₁_norm
  have hχ_id_norm : (∑ u : Qubits a_copy, ‖χ_id u‖ ^ 2) = 1 := r4_norm_sq_padZero_gradState d a_raw
  have hsum_split :
      (∑ z : Qubits a,
        ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
          ((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z -
          r4_gradBankVec d a_raw a_P z‖ ^ 2) =
      ∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (r4_bankSplitEquiv d a_raw a_P)
      (fun p => ‖(ψ₁' p.1 * ψ₁' p.2.1 - χ_id p.1 * χ_id p.2.1) *
        r4_ket0Anc (d * (1 + a_P)) p.2.2‖ ^ 2)
      (fun z => ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
        ((r4_cPrep (a_P := a_P) U_raw).unitary.mulVec (r4_ket0Anc a)) z -
        r4_gradBankVec d a_raw a_P z‖ ^ 2)
      (fun p => by
        have h1 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_copy1Emb d a_raw a_P = p.1 := by
          funext i; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            r4_copy1Emb_apply, Fin.append_left]
        have h2 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_copy2Emb d a_raw a_P = p.2.1 := by
          funext i; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            r4_copy2Emb_apply, Fin.append_right, Fin.append_left]
        have h3 : r4_bankSplitEquiv d a_raw a_P p ∘ r4_scratchEmb d a_raw a_P = p.2.2 := by
          funext k; simp only [r4_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            r4_scratchEmb_apply, Fin.append_right]
        rw [hmulVec_eq, r4_gradBankVec, h1, h2, h3, hphase_sq]
        congr 1; congr 1
        dsimp only [ψ₁', χ_id]
        ring)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hfactor : ∀ p₃ : Qubits (d * (1 + a_P)),
        ‖(ψ₁' p₁ * ψ₁' p₂ - χ_id p₁ * χ_id p₂) * r4_ket0Anc (d * (1 + a_P)) p₃‖ ^ 2 =
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2 *
          ‖r4_ket0Anc (d * (1 + a_P)) p₃‖ ^ 2 := by
      intro p₃
      rw [norm_mul, mul_pow]
      congr 2; ring
    simp_rw [hfactor, ← Finset.mul_sum, r4_norm_sq_ket0Anc, mul_one]
  rw [hsum_split]
  let v₁ : EuclideanSpace ℂ (Qubits a_copy × Qubits a_copy) :=
    WithLp.toLp 2 fun p => (ψ₁' p.1 - χ_id p.1) * ψ₁' p.2
  let v₂ : EuclideanSpace ℂ (Qubits a_copy × Qubits a_copy) :=
    WithLp.toLp 2 fun p => χ_id p.1 * (ψ₁' p.2 - χ_id p.2)
  have hnorm_v : Real.sqrt (∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
      ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2) = ‖v₁ + v₂‖ := by
    have hsum_eq : (∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2) =
        ∑ p : Qubits a_copy × Qubits a_copy, ‖(v₁ + v₂).ofLp p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; rfl
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq (v₁ + v₂), Real.sqrt_sq (norm_nonneg _)]
  have hv₁ : ‖v₁‖ ≤ ((1 : ℝ) / 2) ^ d := by
    have hsq : ‖v₁‖ ^ 2 = (∑ p₁ : Qubits a_copy, ‖ψ₁' p₁ - χ_id p₁‖ ^ 2) *
        (∑ p₂ : Qubits a_copy, ‖ψ₁' p₂‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by simp [v₁, mul_pow]
    rw [hψ₁'_norm, mul_one] at hsq
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg v₁)] at hrt
    rw [hrt]; exact hdiff_single
  have hv₂ : ‖v₂‖ ≤ ((1 : ℝ) / 2) ^ d := by
    have hsq : ‖v₂‖ ^ 2 = (∑ p₁ : Qubits a_copy, ‖χ_id p₁‖ ^ 2) *
        (∑ p₂ : Qubits a_copy, ‖ψ₁' p₂ - χ_id p₂‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by simp [v₂, mul_pow]
    rw [hχ_id_norm, one_mul] at hsq
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg v₂)] at hrt
    rw [hrt]; exact hdiff_single
  rw [hnorm_v]
  calc ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
    _ ≤ ((1 : ℝ) / 2) ^ d + ((1 : ℝ) / 2) ^ d := add_le_add hv₁ hv₂
    _ = 2 * ((1 : ℝ) / 2) ^ d := by ring

private abbrev r4_N (n d a_raw a_P : ℕ) : ℕ :=
  n + ((d + a_raw) + ((d + a_raw) + d * (1 + a_P)))

private def r4_dataWire (n d a_raw a_P : ℕ) (q : Fin n) : Fin (r4_N n d a_raw a_P) :=
  Fin.castAdd ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) q

private def r4_dataWireEmb (n d a_raw a_P : ℕ) : Fin n ↪ Fin (r4_N n d a_raw a_P) :=
  ⟨r4_dataWire n d a_raw a_P, Fin.castAdd_injective _ _⟩

private def r4_catWire (n d a_raw a_P : ℕ) (v : Fin d) : Fin (r4_N n d a_raw a_P) :=
  Fin.natAdd n (r4_copy1Emb d a_raw a_P (Fin.castAdd a_raw v))

private def r4_spareWire (n d a_raw a_P : ℕ) (v : Fin d) : Fin (r4_N n d a_raw a_P) :=
  Fin.natAdd n (r4_copy2Emb d a_raw a_P (Fin.castAdd a_raw v))

private def r4_scratchWire (n d a_raw a_P : ℕ) (v : Fin d) (k : Fin (1 + a_P)) :
    Fin (r4_N n d a_raw a_P) :=
  Fin.natAdd n (r4_scratchEmb d a_raw a_P (finProdFinEquiv (v, k)))

private theorem r4_catWire_inj (n d a_raw a_P : ℕ) {u v : Fin d} :
    r4_catWire n d a_raw a_P u = r4_catWire n d a_raw a_P v ↔ u = v := by
  simp [Fin.ext_iff, r4_catWire, r4_copy1Emb_val]

private theorem r4_spareWire_inj (n d a_raw a_P : ℕ) {u v : Fin d} :
    r4_spareWire n d a_raw a_P u = r4_spareWire n d a_raw a_P v ↔ u = v := by
  simp [Fin.ext_iff, r4_spareWire, r4_copy2Emb_val]

private theorem r4_scratchWire_inj (n d a_raw a_P : ℕ) {v₁ v₂ : Fin d} {k₁ k₂ : Fin (1 + a_P)} :
    r4_scratchWire n d a_raw a_P v₁ k₁ = r4_scratchWire n d a_raw a_P v₂ k₂ ↔
      v₁ = v₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    have h1 := finProdFinEquiv.injective
      ((r4_scratchEmb d a_raw a_P).injective (Fin.natAdd_injective _ n h))
    exact Prod.ext_iff.mp h1
  · rintro ⟨rfl, rfl⟩; rfl

private theorem r4_catWire_ne_spareWire (n d a_raw a_P : ℕ) (u v : Fin d) :
    r4_catWire n d a_raw a_P u ≠ r4_spareWire n d a_raw a_P v := by
  have hu := u.2
  simp [Fin.ext_iff, r4_catWire, r4_spareWire, r4_copy1Emb_val, r4_copy2Emb_val]
  omega

private theorem r4_catWire_ne_scratchWire (n d a_raw a_P : ℕ) (u v : Fin d) (k : Fin (1 + a_P)) :
    r4_catWire n d a_raw a_P u ≠ r4_scratchWire n d a_raw a_P v k := by
  have hu := u.2
  simp [Fin.ext_iff, r4_catWire, r4_scratchWire, r4_copy1Emb_val, r4_scratchEmb_val]
  omega

private theorem r4_spareWire_ne_scratchWire (n d a_raw a_P : ℕ) (u v : Fin d) (k : Fin (1 + a_P)) :
    r4_spareWire n d a_raw a_P u ≠ r4_scratchWire n d a_raw a_P v k := by
  have hu := u.2
  simp [Fin.ext_iff, r4_spareWire, r4_scratchWire, r4_copy2Emb_val, r4_scratchEmb_val]
  omega

private theorem r4_dataWire_ne_catWire (n d a_raw a_P : ℕ) (q : Fin n) (u : Fin d) :
    r4_dataWire n d a_raw a_P q ≠ r4_catWire n d a_raw a_P u := by
  simp [Fin.ext_iff, r4_dataWire, r4_catWire, r4_copy1Emb]
  omega

private theorem r4_dataWire_ne_spareWire (n d a_raw a_P : ℕ) (q : Fin n) (u : Fin d) :
    r4_dataWire n d a_raw a_P q ≠ r4_spareWire n d a_raw a_P u := by
  simp [Fin.ext_iff, r4_dataWire, r4_spareWire, r4_copy2Emb]
  omega

private theorem r4_dataWire_ne_scratchWire (n d a_raw a_P : ℕ) (q : Fin n) (v : Fin d)
    (k : Fin (1 + a_P)) :
    r4_dataWire n d a_raw a_P q ≠ r4_scratchWire n d a_raw a_P v k := by
  simp [Fin.ext_iff, r4_dataWire, r4_scratchWire, r4_scratchEmb]
  omega

private def r4_ValidTarget (n d a_raw a_P s : ℕ) (target : Fin (r4_N n d a_raw a_P)) : Prop :=
  (∀ v : Fin d, v.1 ≤ s → target ≠ r4_catWire n d a_raw a_P v) ∧
  (∀ v : Fin d, v.1 ≤ s → target ≠ r4_spareWire n d a_raw a_P v) ∧
  (∀ v : Fin d, v.1 ≤ s → ∀ k : Fin (1 + a_P), target ≠ r4_scratchWire n d a_raw a_P v k)

private theorem r4_ValidTarget_dataWire (n d a_raw a_P s : ℕ) (q : Fin n) :
    r4_ValidTarget n d a_raw a_P s (r4_dataWire n d a_raw a_P q) :=
  ⟨fun v _ => r4_dataWire_ne_catWire n d a_raw a_P q v,
   fun v _ => r4_dataWire_ne_spareWire n d a_raw a_P q v,
   fun v _ k => r4_dataWire_ne_scratchWire n d a_raw a_P q v k⟩

private theorem r4_ValidTarget_pred {n d a_raw a_P s' : ℕ} {target : Fin (r4_N n d a_raw a_P)}
    (h : r4_ValidTarget n d a_raw a_P (s' + 1) target) :
    r4_ValidTarget n d a_raw a_P s' target :=
  ⟨fun v hv => h.1 v (by omega),
   fun v hv => h.2.1 v (by omega),
   fun v hv k => h.2.2 v (by omega) k⟩

private theorem r4_targ_ne_spare (n d a_raw a_P s : ℕ) (target : Fin (r4_N n d a_raw a_P))
    (u : Fin d) (hus : u.1 ≤ s) (ht : r4_ValidTarget n d a_raw a_P s target) :
    target ≠ r4_spareWire n d a_raw a_P u :=
  ht.2.1 u hus

private def r4_w1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

private def r4_emb4P (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target) :
    Fin (4 + a_P) ↪ Fin (r4_N n d a_raw a_P) :=
  ⟨Fin.addCases
    (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => r4_catWire n d a_raw a_P u
      | ⟨1, _⟩ => target
      | ⟨2, _⟩ => r4_spareWire n d a_raw a_P u
      | ⟨3, _⟩ => r4_scratchWire n d a_raw a_P u ⟨0, Nat.add_pos_left Nat.one_pos a_P⟩)
    (fun r : Fin a_P => r4_scratchWire n d a_raw a_P u ⟨1 + r.1, by omega⟩),
   by
    intro i j hij
    have h01 : r4_catWire n d a_raw a_P u ≠ target := (htarg.1 u le_rfl).symm
    have h02 : r4_catWire n d a_raw a_P u ≠ r4_spareWire n d a_raw a_P u :=
      r4_catWire_ne_spareWire n d a_raw a_P u u
    have h0s : ∀ k, r4_catWire n d a_raw a_P u ≠ r4_scratchWire n d a_raw a_P u k :=
      fun k => r4_catWire_ne_scratchWire n d a_raw a_P u u k
    have h12 : target ≠ r4_spareWire n d a_raw a_P u := htarg.2.1 u le_rfl
    have h1s : ∀ k, target ≠ r4_scratchWire n d a_raw a_P u k :=
      fun k => htarg.2.2 u le_rfl k
    have h2s : ∀ k, r4_spareWire n d a_raw a_P u ≠ r4_scratchWire n d a_raw a_P u k :=
      fun k => r4_spareWire_ne_scratchWire n d a_raw a_P u u k
    induction i using Fin.addCases with
    | left i₀ =>
        induction j using Fin.addCases with
        | left j₀ =>
            simp only [Fin.addCases_left] at hij
            fin_cases i₀ <;> fin_cases j₀ <;> simp at hij ⊢
            · exact absurd hij h01
            · exact absurd hij h02
            · exact absurd hij (h0s _)
            · exact absurd hij.symm h01
            · exact absurd hij h12
            · exact absurd hij (h1s _)
            · exact absurd hij.symm h02
            · exact absurd hij.symm h12
            · exact absurd hij (h2s _)
            · exact absurd hij.symm (h0s _)
            · exact absurd hij.symm (h1s _)
            · exact absurd hij.symm (h2s _)
        | right r =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hij
            fin_cases i₀ <;> simp at hij
            · exact absurd hij (h0s _)
            · exact absurd hij (h1s _)
            · exact absurd hij (h2s _)
            · rw [r4_scratchWire_inj] at hij
              have hkv := congrArg Fin.val hij.2
              dsimp at hkv
              omega
    | right r₁ =>
        induction j using Fin.addCases with
        | left j₀ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hij
            fin_cases j₀ <;> simp at hij
            · exact absurd hij.symm (h0s _)
            · exact absurd hij.symm (h1s _)
            · exact absurd hij.symm (h2s _)
            · rw [r4_scratchWire_inj] at hij
              have hkv := congrArg Fin.val hij.2
              dsimp at hkv
              omega
        | right r₂ =>
            simp only [Fin.addCases_right] at hij
            rw [r4_scratchWire_inj] at hij
            have hkv := congrArg Fin.val hij.2
            dsimp at hkv
            exact congrArg (Fin.natAdd 4) (Fin.ext (by omega))⟩

@[simp] private lemma r4_emb4P_0 (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target) :
    r4_emb4P n d a_raw a_P u target htarg 0 = r4_catWire n d a_raw a_P u := by
  have h : (0 : Fin (4 + a_P)) = Fin.castAdd a_P 0 := Fin.ext (by simp)
  rw [h]; dsimp only [r4_emb4P]; simp [Fin.addCases_left]

@[simp] private lemma r4_emb4P_1 (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target) :
    r4_emb4P n d a_raw a_P u target htarg 1 = target := by
  have h : (1 : Fin (4 + a_P)) = Fin.castAdd a_P 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 4 + a_P)])
  rw [h]; dsimp only [r4_emb4P]; simp [Fin.addCases_left]

@[simp] private lemma r4_emb4P_2 (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target) :
    r4_emb4P n d a_raw a_P u target htarg 2 = r4_spareWire n d a_raw a_P u := by
  have h : (2 : Fin (4 + a_P)) = Fin.castAdd a_P 2 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 4 + a_P)])
  rw [h]; dsimp only [r4_emb4P]; simp [Fin.addCases_left]

@[simp] private lemma r4_emb4P_3 (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target) :
    r4_emb4P n d a_raw a_P u target htarg 3 =
      r4_scratchWire n d a_raw a_P u ⟨0, Nat.add_pos_left Nat.one_pos a_P⟩ := by
  have h : (3 : Fin (4 + a_P)) = Fin.castAdd a_P 3 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + a_P)])
  rw [h]; dsimp only [r4_emb4P]; simp [Fin.addCases_left]

@[simp] private lemma r4_emb4P_natAdd (n d a_raw a_P : ℕ) (u : Fin d)
    (target : Fin (r4_N n d a_raw a_P)) (htarg : r4_ValidTarget n d a_raw a_P u.1 target)
    (r : Fin a_P) :
    r4_emb4P n d a_raw a_P u target htarg (Fin.natAdd 4 r) =
      r4_scratchWire n d a_raw a_P u ⟨1 + r.1, by omega⟩ := by
  dsimp only [r4_emb4P]; simp [Fin.addCases_right]

private lemma r4_ValidTarget_of_emb (n d a_raw a_P m' : ℕ) (hm : m' + 3 < d)
    {target : Fin (r4_N n d a_raw a_P)}
    (htarg : r4_ValidTarget n d a_raw a_P (m' + 3) target) (w : Fin (4 + a_P)) :
    r4_ValidTarget n d a_raw a_P (m' + 2)
      (r4_emb4P n d a_raw a_P ⟨m' + 3, hm⟩ target htarg w) := by
  let u : Fin d := ⟨m' + 3, hm⟩
  induction w using Fin.addCases with
  | left i =>
      fin_cases i
      · change r4_ValidTarget n d a_raw a_P (m' + 2) (r4_catWire n d a_raw a_P u)
        refine ⟨fun v hv h => ?_, fun v _ => r4_catWire_ne_spareWire n d a_raw a_P u v,
          fun v _ k => r4_catWire_ne_scratchWire n d a_raw a_P u v k⟩
        rw [r4_catWire_inj] at h; subst h; simp [u] at hv
      · change r4_ValidTarget n d a_raw a_P (m' + 2) target
        exact r4_ValidTarget_pred htarg
      · change r4_ValidTarget n d a_raw a_P (m' + 2) (r4_spareWire n d a_raw a_P u)
        refine ⟨fun v _ => (r4_catWire_ne_spareWire n d a_raw a_P v u).symm,
          fun v hv h => ?_, fun v _ k => r4_spareWire_ne_scratchWire n d a_raw a_P u v k⟩
        rw [r4_spareWire_inj] at h; subst h; simp [u] at hv
      · change r4_ValidTarget n d a_raw a_P (m' + 2)
          (r4_scratchWire n d a_raw a_P u ⟨0, Nat.add_pos_left Nat.one_pos a_P⟩)
        refine ⟨fun v _ => (r4_catWire_ne_scratchWire n d a_raw a_P v u _).symm,
          fun v _ => (r4_spareWire_ne_scratchWire n d a_raw a_P v u _).symm,
          fun v hv k h => ?_⟩
        rw [r4_scratchWire_inj] at h
        have hvu := h.1; subst hvu; simp [u] at hv
  | right r =>
      rw [r4_emb4P_natAdd]
      refine ⟨fun v _ => (r4_catWire_ne_scratchWire n d a_raw a_P v u _).symm,
        fun v _ => (r4_spareWire_ne_scratchWire n d a_raw a_P v u _).symm,
        fun v hv k h => ?_⟩
      rw [r4_scratchWire_inj] at h
      have hvu := h.1; subst hvu; simp at hv

private lemma r4_emb4P_disj (n d a_raw a_P m' : ℕ) (hm : m' + 3 < d)
    {target : Fin (r4_N n d a_raw a_P)}
    (htarg : r4_ValidTarget n d a_raw a_P (m' + 3) target) :
    let emb := r4_emb4P n d a_raw a_P ⟨m' + 3, hm⟩ target htarg
    (∀ v : Fin d, v.1 ≤ m' + 2 → r4_catWire n d a_raw a_P v ∉ Set.range emb) ∧
    (∀ v : Fin d, v.1 ≤ m' + 2 → r4_spareWire n d a_raw a_P v ∉ Set.range emb) ∧
    (∀ v : Fin d, v.1 ≤ m' + 2 → ∀ k : Fin (1 + a_P),
      r4_scratchWire n d a_raw a_P v k ∉ Set.range emb) := by
  intro emb
  refine ⟨?_, ?_, ?_⟩
  · intro v hv ⟨w, hw⟩
    have hvt := r4_ValidTarget_of_emb n d a_raw a_P m' hm htarg w
    exact absurd hw (hvt.1 v hv)
  · intro v hv ⟨w, hw⟩
    have hvt := r4_ValidTarget_of_emb n d a_raw a_P m' hm htarg w
    exact absurd hw (hvt.2.1 v hv)
  · intro v hv k ⟨w, hw⟩
    have hvt := r4_ValidTarget_of_emb n d a_raw a_P m' hm htarg w
    exact absurd hw (hvt.2.2 v hv k)

private noncomputable def r4_θ (s : ℕ) : ℝ := Real.pi / 2 ^ s

private theorem r4_two_mul_θ_succ (s : ℕ) : 2 * r4_θ (s + 1) = r4_θ s := by
  simp only [r4_θ, pow_succ]
  ring

private theorem r4_rotOnWire_two_add_neg {N : ℕ} (s : ℕ) (q : Fin N) :
    r4_rotOnWire (r4_θ s) q * r4_rotOnWire (-r4_θ (s + 1)) q = r4_rotOnWire (r4_θ (s + 1)) q := by
  rw [← r4s2_rotOnWire_add, ← r4_two_mul_θ_succ s]
  congr 1; ring

private abbrev r4_Bank (d : ℕ) : Type := Fin d → Bool

private noncomputable def r4_bankVec (d : ℕ) (bank : r4_Bank d) (v : Fin d) : Bool → ℂ :=
  if bank v then resourceVec (r4_θ v.1) else plusVec

private theorem r4_norm_sq_bankVec (d : ℕ) (bank : r4_Bank d) (v : Fin d) :
    ‖r4_bankVec d bank v false‖ ^ 2 + ‖r4_bankVec d bank v true‖ ^ 2 = 1 := by
  dsimp only [r4_bankVec]
  split_ifs
  · exact r4s2_norm_sq_resourceVec _
  · exact r4s2_norm_sq_plusVec

private def r4_emptyCount {d : ℕ} (bank : r4_Bank d) : ℕ :=
  (Finset.univ.filter fun u : Fin d => !bank u).card

private theorem r4_emptyCount_pos_of_false {d : ℕ} (bank : r4_Bank d)
    (u : Fin d) (hu : bank u = false) :
    1 ≤ r4_emptyCount bank := by
  dsimp only [r4_emptyCount]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hu]⟩⟩

private theorem r4_emptyCount_update_false {d : ℕ} (bank : r4_Bank d)
    (u : Fin d) (hu : bank u = true) :
    r4_emptyCount (Function.update bank u false) = r4_emptyCount bank + 1 := by
  dsimp only [r4_emptyCount]
  have hset : Finset.univ.filter (fun v : Fin d => !Function.update bank u false v) =
      insert u (Finset.univ.filter fun v : Fin d => !bank v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = u
    · subst hv; simp [hu]
    · simp [hv]
  have hnot : u ∉ Finset.univ.filter (fun v : Fin d => !bank v) := by simp [hu]
  rw [hset, Finset.card_insert_of_notMem hnot]

private theorem r4_emptyCount_update_true {d : ℕ} (bank : r4_Bank d)
    (u : Fin d) (hu : bank u = false) :
    r4_emptyCount (Function.update bank u true) + 1 = r4_emptyCount bank := by
  dsimp only [r4_emptyCount]
  have hset : Finset.univ.filter (fun v : Fin d => !bank v) =
      insert u (Finset.univ.filter fun v : Fin d => !Function.update bank u true v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = u
    · subst hv; simp [hu]
    · simp [hv]
  have hnot : u ∉ Finset.univ.filter (fun v : Fin d => !Function.update bank u true v) := by simp
  rw [hset, Finset.card_insert_of_notMem hnot]

private def r4_HasAncStateLe (n d a_raw a_P s_bound : ℕ) (bank : r4_Bank d) {m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ) : Prop :=
  (∀ v : Fin d, v.1 ≤ s_bound →
    r4_HasPureWire (r4_catWire n d a_raw a_P v) (resourceVec (r4_θ v.1)) σ) ∧
  (∀ v : Fin d, v.1 ≤ s_bound →
    r4_HasPureWire (r4_spareWire n d a_raw a_P v) (r4_bankVec d bank v) σ) ∧
  (∀ t : Fin d, t.1 ≤ s_bound → ∀ k : Fin (1 + a_P),
    r4_HasPureWire (r4_scratchWire n d a_raw a_P t k) (basisVec false) σ)

private theorem r4_HasAncStateLe_mono {n d a_raw a_P s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {bank : r4_Bank d} {m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ}
    (h : r4_HasAncStateLe n d a_raw a_P s₂ bank σ) :
    r4_HasAncStateLe n d a_raw a_P s₁ bank σ :=
  ⟨fun v hv => h.1 v (le_trans hv hs),
   fun v hv => h.2.1 v (le_trans hv hs),
   fun t ht k => h.2.2 t (le_trans ht hs) k⟩

private theorem r4_hasPureWire_gradBankVec_cat {n d a_raw a_P m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (v : Fin d) :
    r4_HasPureWire (r4_catWire n d a_raw a_P v) (resourceVec (r4_θ v.1))
      (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) := by
  let idx := r4_copy1Emb d a_raw a_P (Fin.castAdd a_raw v)
  let rest : Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) → ℂ := fun z =>
    ((∏ j ∈ Finset.univ.erase v,
        resourceVec (r4_θ j.1) (z (r4_copy1Emb d a_raw a_P (Fin.castAdd a_raw j)))) *
      (∏ k : Fin a_raw, basisVec false (z (r4_copy1Emb d a_raw a_P (Fin.natAdd d k))))) *
    (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy2Emb d a_raw a_P) *
    r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P)
  refine r4s2_hasPureWire_tensorAncVec_of_factor idx (resourceVec (r4_θ v.1))
    (r4s2_norm_sq_resourceVec _) (r4_gradBankVec d a_raw a_P) rest ?_ ?_ ρ
  · intro z
    dsimp only [r4_gradBankVec, rest, idx, r4_θ]
    rw [r4_padZero_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin d => resourceVec (Real.pi / 2 ^ j.1)
        ((z ∘ r4_copy1Emb d a_raw a_P) (Fin.castAdd a_raw j)))
      (Finset.mem_univ v)]
    simp only [Function.comp_apply]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy2 : r4_setWire idx b z ∘ r4_copy2Emb d a_raw a_P = z ∘ r4_copy2Emb d a_raw a_P := by
      funext i
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy1Emb_val, r4_copy2Emb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    have hscr : r4_setWire idx b z ∘ r4_scratchEmb d a_raw a_P = z ∘ r4_scratchEmb d a_raw a_P := by
      funext t
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy1Emb_val, r4_scratchEmb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    rw [hcopy2, hscr]
    congr 2
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : r4_copy1Emb d a_raw a_P (Fin.castAdd a_raw j) ≠ idx := by
        intro heq
        apply (Finset.mem_erase.1 hj).1
        exact Fin.castAdd_injective d a_raw ((r4_copy1Emb d a_raw a_P).injective heq)
      rw [r4s2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hne : r4_copy1Emb d a_raw a_P (Fin.natAdd d k) ≠ idx := by
        intro heq
        have hv := congrArg Fin.val ((r4_copy1Emb d a_raw a_P).injective heq)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hvlt := v.2; omega
      rw [r4s2_setWire_of_ne hne]

private theorem r4_hasPureWire_gradBankVec_spare {n d a_raw a_P m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (v : Fin d) :
    r4_HasPureWire (r4_spareWire n d a_raw a_P v) (resourceVec (r4_θ v.1))
      (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) := by
  let idx := r4_copy2Emb d a_raw a_P (Fin.castAdd a_raw v)
  let rest : Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) → ℂ := fun z =>
    (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy1Emb d a_raw a_P) *
    ((∏ j ∈ Finset.univ.erase v,
        resourceVec (r4_θ j.1) (z (r4_copy2Emb d a_raw a_P (Fin.castAdd a_raw j)))) *
      (∏ k : Fin a_raw, basisVec false (z (r4_copy2Emb d a_raw a_P (Fin.natAdd d k))))) *
    r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P)
  refine r4s2_hasPureWire_tensorAncVec_of_factor idx (resourceVec (r4_θ v.1))
    (r4s2_norm_sq_resourceVec _) (r4_gradBankVec d a_raw a_P) rest ?_ ?_ ρ
  · intro z
    dsimp only [r4_gradBankVec, rest, idx, r4_θ]
    rw [r4_padZero_eq_prod a_raw (z ∘ r4_copy2Emb d a_raw a_P)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin d => resourceVec (Real.pi / 2 ^ j.1)
        ((z ∘ r4_copy2Emb d a_raw a_P) (Fin.castAdd a_raw j)))
      (Finset.mem_univ v)]
    simp only [Function.comp_apply]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy1 : r4_setWire idx b z ∘ r4_copy1Emb d a_raw a_P = z ∘ r4_copy1Emb d a_raw a_P := by
      funext i
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy1Emb_val, r4_copy2Emb_val, Fin.val_castAdd] at hv
      have hilt := i.2; omega
    have hscr : r4_setWire idx b z ∘ r4_scratchEmb d a_raw a_P = z ∘ r4_scratchEmb d a_raw a_P := by
      funext t
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy2Emb_val, r4_scratchEmb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    rw [hcopy1, hscr]
    congr 1; congr 1; congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : r4_copy2Emb d a_raw a_P (Fin.castAdd a_raw j) ≠ idx := by
        intro heq
        apply (Finset.mem_erase.1 hj).1
        exact Fin.castAdd_injective d a_raw ((r4_copy2Emb d a_raw a_P).injective heq)
      rw [r4s2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hne : r4_copy2Emb d a_raw a_P (Fin.natAdd d k) ≠ idx := by
        intro heq
        have hv := congrArg Fin.val ((r4_copy2Emb d a_raw a_P).injective heq)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hvlt := v.2; omega
      rw [r4s2_setWire_of_ne hne]

private theorem r4_hasPureWire_gradBankVec_scratch {n d a_raw a_P m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (v : Fin d) (k : Fin (1 + a_P)) :
    r4_HasPureWire (r4_scratchWire n d a_raw a_P v k) (basisVec false)
      (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) := by
  let p := finProdFinEquiv (v, k)
  let idx := r4_scratchEmb d a_raw a_P p
  let rest : Qubits ((d + a_raw) + ((d + a_raw) + d * (1 + a_P))) → ℂ := fun z =>
    (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy1Emb d a_raw a_P) *
    (padZero a_raw (gradState d)).ofLp (z ∘ r4_copy2Emb d a_raw a_P) *
    (∏ p' ∈ Finset.univ.erase p, basisVec false (z (r4_scratchEmb d a_raw a_P p')))
  refine r4s2_hasPureWire_tensorAncVec_of_factor idx (basisVec false)
    (r4s2_norm_sq_basisVec false) (r4_gradBankVec d a_raw a_P) rest ?_ ?_ ρ
  · intro z
    dsimp only [r4_gradBankVec, rest, idx]
    have hket : r4_ket0Anc (d * (1 + a_P)) (z ∘ r4_scratchEmb d a_raw a_P) =
        ∏ p' : Fin (d * (1 + a_P)), basisVec false (z (r4_scratchEmb d a_raw a_P p')) := by
      simp only [r4_ket0Anc]
      by_cases h : z ∘ r4_scratchEmb d a_raw a_P = fun _ => false
      · rw [if_pos h]
        symm
        exact Finset.prod_eq_one fun p' _ => by
          have hp' : z (r4_scratchEmb d a_raw a_P p') = false := congrFun h p'
          simp only [basisVec, hp', ↓reduceIte]
      · rw [if_neg h]
        have hnot : ∃ p' : Fin (d * (1 + a_P)), z (r4_scratchEmb d a_raw a_P p') ≠ false := by
          by_contra hall; push_neg at hall; exact h (funext hall)
        rcases hnot with ⟨p', hp'⟩
        symm; exact Finset.prod_eq_zero (Finset.mem_univ p') (by rw [basisVec, if_neg hp'])
    rw [hket, ← Finset.mul_prod_erase Finset.univ
      (fun p' : Fin (d * (1 + a_P)) => basisVec false (z (r4_scratchEmb d a_raw a_P p')))
      (Finset.mem_univ p)]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy1 : r4_setWire idx b z ∘ r4_copy1Emb d a_raw a_P = z ∘ r4_copy1Emb d a_raw a_P := by
      funext i
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy1Emb_val, r4_scratchEmb_val] at hv
      have hilt := i.2; omega
    have hcopy2 : r4_setWire idx b z ∘ r4_copy2Emb d a_raw a_P = z ∘ r4_copy2Emb d a_raw a_P := by
      funext i
      apply r4s2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, r4_copy2Emb_val, r4_scratchEmb_val] at hv
      have hilt := i.2; omega
    rw [hcopy1, hcopy2]
    congr 1
    refine Finset.prod_congr rfl fun p' hp' => ?_
    have hne : r4_scratchEmb d a_raw a_P p' ≠ idx := by
      intro heq
      apply (Finset.mem_erase.1 hp').1
      exact (r4_scratchEmb d a_raw a_P).injective heq
    rw [r4s2_setWire_of_ne hne]

private theorem r4_HasAncStateLe_init (n d a_raw a_P : ℕ) {m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_HasAncStateLe n d a_raw a_P (d - 1) (fun _ => true)
      (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) := by
  refine ⟨fun v _ => r4_hasPureWire_gradBankVec_cat ρ v, fun v _ => ?_,
    fun t _ k => r4_hasPureWire_gradBankVec_scratch ρ t k⟩
  dsimp only [r4_bankVec]
  rw [if_pos rfl]
  exact r4_hasPureWire_gradBankVec_spare ρ v

private theorem r4_HasAncStateLe_unitConj_embedOp
    {r n d a_raw a_P s_bound m_ref : ℕ}
    (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin (r4_N n d a_raw a_P))
    (hw_cat : ∀ v : Fin d, v.1 ≤ s_bound → r4_catWire n d a_raw a_P v ∉ Set.range w)
    (hw_spare : ∀ v : Fin d, v.1 ≤ s_bound → r4_spareWire n d a_raw a_P v ∉ Set.range w)
    (hw_scr : ∀ t : Fin d, t.1 ≤ s_bound → ∀ k : Fin (1 + a_P),
      r4_scratchWire n d a_raw a_P t k ∉ Set.range w)
    {bank : r4_Bank d}
    {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ}
    (h : r4_HasAncStateLe n d a_raw a_P s_bound bank σ) :
    r4_HasAncStateLe n d a_raw a_P s_bound bank (r4_unitConj (embedOp M w) σ) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht k => ?_⟩
  · dsimp only [r4_HasPureWire]
    rw [← r4s2_traceAndSetWire_unitConj_embedOp M w (hw_cat v hv), h.1 v hv]
  · dsimp only [r4_HasPureWire]
    rw [← r4s2_traceAndSetWire_unitConj_embedOp M w (hw_spare v hv), h.2.1 v hv]
  · dsimp only [r4_HasPureWire]
    rw [← r4s2_traceAndSetWire_unitConj_embedOp M w (hw_scr t ht k), h.2.2 t ht k]

private theorem r4_HasAncStateLe_unitConj_data
    {r n d a_raw a_P s_bound m_ref : ℕ}
    (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin n)
    {bank : r4_Bank d}
    {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ}
    (h : r4_HasAncStateLe n d a_raw a_P s_bound bank σ) :
    r4_HasAncStateLe n d a_raw a_P s_bound bank
      (r4_unitConj (embedOp M (w.trans (r4_dataWireEmb n d a_raw a_P))) σ) :=
  r4_HasAncStateLe_unitConj_embedOp M (w.trans (r4_dataWireEmb n d a_raw a_P))
    (fun v _ => by rintro ⟨i, hi⟩; exact r4_dataWire_ne_catWire n d a_raw a_P (w i) v hi)
    (fun v _ => by rintro ⟨i, hi⟩; exact r4_dataWire_ne_spareWire n d a_raw a_P (w i) v hi)
    (fun t _ k => by rintro ⟨i, hi⟩; exact r4_dataWire_ne_scratchWire n d a_raw a_P (w i) t k hi) h

private theorem r4_HasAncStateLe_of_proj_smul
    {n d a_raw a_P s_bound m_ref : ℕ} (q : Fin (r4_N n d a_raw a_P)) (out : Bool) {p : ℝ}
    (hp : p ≠ 0)
    (hq_cat : ∀ v : Fin d, v.1 ≤ s_bound → q ≠ r4_catWire n d a_raw a_P v)
    (hq_spare : ∀ v : Fin d, v.1 ≤ s_bound → q ≠ r4_spareWire n d a_raw a_P v)
    (hq_scr : ∀ t : Fin d, t.1 ≤ s_bound → ∀ k : Fin (1 + a_P),
      q ≠ r4_scratchWire n d a_raw a_P t k)
    {bank : r4_Bank d}
    {σ σ_out : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ}
    (h : r4_HasAncStateLe n d a_raw a_P s_bound bank σ)
    (heq : r4_unitConj (AdaptiveCircuit.proj q out) σ = (p : ℂ) • σ_out) :
    r4_HasAncStateLe n d a_raw a_P s_bound bank σ_out := by
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hcancel : ∀ q_anc : Fin (r4_N n d a_raw a_P), q_anc ≠ q →
      ∀ v : Bool → ℂ, r4_HasPureWire q_anc v σ → r4_HasPureWire q_anc v σ_out := by
    intro q_anc hne v hpure
    have h1 : (p : ℂ) • r4_traceAndSetWire q_anc v σ_out = (p : ℂ) • σ_out := by
      rw [← r4s2_traceAndSetWire_smul, ← heq,
        ← r4s2_traceAndSetWire_unitConj_proj hne out v σ, hpure, heq]
    exact smul_right_injective _ hpc h1
  exact ⟨fun v hv => hcancel _ (hq_cat v hv).symm _ (h.1 v hv),
    fun v hv => hcancel _ (hq_spare v hv).symm _ (h.2.1 v hv),
    fun t ht k => hcancel _ (hq_scr t ht k).symm _ (h.2.2 t ht k)⟩

private theorem r4_HasAncStateLe_of_proj_data_smul
    {n d a_raw a_P s_bound m_ref : ℕ} (q : Fin n) (out : Bool) {p : ℝ} (hp : p ≠ 0)
    {bank : r4_Bank d}
    {σ σ_out : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ}
    (h : r4_HasAncStateLe n d a_raw a_P s_bound bank σ)
    (heq : r4_unitConj (AdaptiveCircuit.proj (r4_dataWire n d a_raw a_P q) out) σ = (p : ℂ) • σ_out) :
    r4_HasAncStateLe n d a_raw a_P s_bound bank σ_out :=
  r4_HasAncStateLe_of_proj_smul _ out hp
    (fun v _ => r4_dataWire_ne_catWire n d a_raw a_P q v)
    (fun v _ => r4_dataWire_ne_spareWire n d a_raw a_P q v)
    (fun t _ k => r4_dataWire_ne_scratchWire n d a_raw a_P q t k) h heq

private theorem r4_qubits_add_sum {n a : ℕ} (f : Qubits (n + a) → ℂ) :
    (∑ x : Qubits (n + a), f x) = ∑ x : Qubits n, ∑ j : Qubits a, f (Fin.append x j) := by
  let eqv : Qubits n × Qubits a ≃ Qubits (n + a) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
      left_inv := fun p => Prod.ext (funext fun i => Fin.append_left _ _ i)
        (funext fun j => Fin.append_right _ _ j)
      right_inv := fun z => funext fun q => Fin.addCases (fun i => Fin.append_left _ _ i)
        (fun j => Fin.append_right _ _ j) q }
  rw [← Fintype.sum_equiv eqv (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type _

private theorem r4_partialTraceAnc_unitConj_data {n a m_ref : ℕ}
    (K : Matrix (Qubits n) (Qubits n) ℂ)
    (K_big : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ)
    (hK : ∀ y₁ y₂ z₁ z₂,
      K_big (Fin.append y₁ z₁) (Fin.append y₂ z₂) = if z₁ = z₂ then K y₁ y₂ else 0)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (r4_unitConj K_big σ) = r4_unitConj K (r4_partialTraceAnc σ) := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [r4_partialTraceAnc, r4_unitConj, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL : ∀ j : Qubits a,
      (∑ i₃ : Fin m_ref, ∑ u₁ : Qubits (n + a),
        (∑ i₄ : Fin m_ref, ∑ u₂ : Qubits (n + a),
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K_big (Fin.append y₁ j) u₂) *
            σ (i₄, u₂) (i₃, u₁)) *
          star ((if i₂ = i₃ then (1 : ℂ) else 0) * K_big (Fin.append y₂ j) u₁)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    intro j
    rw [Finset.sum_eq_single i₂
      (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    have hi4 : ∀ u₁ : Qubits (n + a),
        (∑ i₄ : Fin m_ref, ∑ u₂ : Qubits (n + a),
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K_big (Fin.append y₁ j) u₂) *
            σ (i₄, u₂) (i₂, u₁)) =
        ∑ u₂ : Qubits (n + a), K_big (Fin.append y₁ j) u₂ * σ (i₁, u₂) (i₂, u₁) := by
      intro u₁
      rw [Finset.sum_eq_single i₁
        (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, one_mul]
    rw [Finset.sum_congr rfl fun u₁ _ => by rw [hi4 u₁]]
    rw [r4_qubits_add_sum (n := n) (a := a)]
    have hinner : ∀ x₂ : Qubits n, ∀ z₂ : Qubits a,
        (∑ u₂ : Qubits (n + a),
          K_big (Fin.append y₁ j) u₂ * σ (i₁, u₂) (i₂, Fin.append x₂ z₂)) *
          star (K_big (Fin.append y₂ j) (Fin.append x₂ z₂)) =
        if z₂ = j then
          (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)
        else 0 := by
      intro x₂ z₂
      rw [hK y₂ x₂ j z₂]
      by_cases hzj : z₂ = j
      · subst hzj
        simp only [↓reduceIte]
        congr 1
        rw [r4_qubits_add_sum (n := n) (a := a)]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have h3 : ∀ z₁ : Qubits a,
            K_big (Fin.append y₁ z₂) (Fin.append x₁ z₁) *
              σ (i₁, Fin.append x₁ z₁) (i₂, Fin.append x₂ z₂) =
            if z₂ = z₁ then K y₁ x₁ * σ (i₁, Fin.append x₁ z₂) (i₂, Fin.append x₂ z₂) else 0 := by
          intro z₁
          rw [hK y₁ x₁ z₂ z₁]
          split_ifs with hzz
          · subst hzz; rfl
          · simp
        rw [Finset.sum_congr rfl fun z₁ _ => h3 z₁, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      · have hne : j ≠ z₂ := Ne.symm hzj
        simp [hzj, hne]
    simp_rw [hinner]
    have h4 : ∀ x₂ : Qubits n,
        (∑ z₂ : Qubits a,
          if z₂ = j then
            (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
              star (K y₂ x₂)
          else 0) =
        (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
          star (K y₂ x₂) := by
      intro x₂; rw [Finset.sum_ite_eq']; simp
    simp_rw [h4, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => hL j]
  rw [Finset.sum_eq_single i₂
    (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte, one_mul]
  have hi4R : ∀ x₂ : Qubits n,
      (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
        ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
          ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) =
      ∑ x₁ : Qubits n,
        K y₁ x₁ * ∑ j : Qubits a, σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) := by
    intro x₂
    rw [Finset.sum_eq_single i₁
      (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
  have hLHS :
      (∑ j : Qubits a, ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ j : Qubits a,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
  have hRHS :
      (∑ x₂ : Qubits n,
        (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
            ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
          star (K y₂ x₂)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ j : Qubits a,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    have hR1 :
        (∑ x₂ : Qubits n,
          (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
            ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
              ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)) =
        ∑ x₂ : Qubits n,
          (∑ x₁ : Qubits n,
            ∑ j : Qubits a, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => congrArg (· * star (K y₂ x₂)) ?_
      rw [hi4R x₂]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
    rw [hR1]
    have hR2 :
        (∑ x₂ : Qubits n,
          (∑ x₁ : Qubits n,
            ∑ j : Qubits a, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)) =
        ∑ x₂ : Qubits n, ∑ x₁ : Qubits n, ∑ j : Qubits a,
          K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_mul _ _ _
    rw [hR2]
    exact Finset.sum_comm
  exact hLHS.trans hRHS.symm

private theorem r4_partialTraceAnc_unitConj_embedOp_data {r n a m_ref : ℕ}
    (M : Matrix (Qubits r) (Qubits r) ℂ) (w : Fin r ↪ Fin n)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc
        (r4_unitConj (embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩)) σ) =
      r4_unitConj (embedOp M w) (r4_partialTraceAnc σ) := by
  refine r4_partialTraceAnc_unitConj_data (embedOp M w) _ ?_ σ
  intro y₁ y₂ z₁ z₂
  let w_big : Fin r ↪ Fin (n + a) := w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩
  change (if ∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q
      then M (Fin.append y₁ z₁ ∘ w_big) (Fin.append y₂ z₂ ∘ w_big) else 0) =
    if z₁ = z₂ then
      (if ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i then M (y₁ ∘ w) (y₂ ∘ w) else 0)
    else 0
  have hcomp : ∀ (y : Qubits n) (z : Qubits a), Fin.append y z ∘ w_big = y ∘ w := by
    intro y z; funext c; exact Fin.append_left y z (w c)
  rw [hcomp y₁ z₁, hcomp y₂ z₂]
  have hcond :
      (∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q) ↔
      (z₁ = z₂ ∧ ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i) := by
    constructor
    · intro h
      refine ⟨funext fun j => ?_, fun i hi => ?_⟩
      · have hj : Fin.natAdd n j ∉ Set.range w_big := by
          rintro ⟨c, hc⟩
          have hc' := congrArg Fin.val hc
          change (Fin.castAdd a (w c)).1 = (Fin.natAdd n j).1 at hc'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hc'
          omega
        simpa [Fin.append_right] using h (Fin.natAdd n j) hj
      · have hi' : Fin.castAdd a i ∉ Set.range w_big := by
          rintro ⟨c, hc⟩; exact hi ⟨c, Fin.castAdd_injective n a hc⟩
        simpa [Fin.append_left] using h (Fin.castAdd a i) hi'
    · rintro ⟨hz, hy⟩ q
      refine Fin.addCases (fun i hq => ?_) (fun j _ => ?_) q
      · rw [Fin.append_left, Fin.append_left]
        apply hy i; rintro ⟨c, rfl⟩; exact hq ⟨c, rfl⟩
      · rw [Fin.append_right, Fin.append_right, hz]
  by_cases h1 : ∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q
  · have h2 := hcond.mp h1
    rw [if_pos h1, if_pos h2.1, if_pos h2.2]
  · rw [if_neg h1]
    by_cases hz : z₁ = z₂
    · rw [if_pos hz]
      have hnot : ¬ ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i := fun hy => h1 (hcond.mpr ⟨hz, hy⟩)
      rw [if_neg hnot]
    · rw [if_neg hz]

private theorem r4_partialTraceAnc_unitConj_proj_data {n a m_ref : ℕ}
    (q : Fin n) (b : Bool)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    r4_partialTraceAnc (r4_unitConj (AdaptiveCircuit.proj (Fin.castAdd a q) b) σ) =
      r4_unitConj (AdaptiveCircuit.proj q b) (r4_partialTraceAnc σ) := by
  refine r4_partialTraceAnc_unitConj_data (AdaptiveCircuit.proj q b) _ ?_ σ
  intro y₁ y₂ z₁ z₂
  simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Fin.append_left]
  by_cases hy : y₁ = y₂ <;> by_cases hz : z₁ = z₂
  · subst hy; subst hz; simp
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hz; funext j
      have := congrFun h (Fin.natAdd n j); simpa [Fin.append_right] using this
    simp [hz, hne]
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hy; funext i
      have := congrFun h (Fin.castAdd a i); simpa [Fin.append_left] using this
    simp [hy, hne]
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hz; funext j
      have := congrFun h (Fin.natAdd n j); simpa [Fin.append_right] using this
    simp [hz, hne]

private theorem r4_partialTraceAnc_tensorAncVec {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    r4_partialTraceAnc (r4_tensorAncVec χ ρ) = ρ := by
  have hsum : (∑ z : Qubits a, χ z * star (χ z)) = 1 := by
    have hmul : ∀ z : Qubits a, χ z * star (χ z) = ((‖χ z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hmul, ← Complex.ofReal_sum, hχ, Complex.ofReal_one]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [r4_partialTraceAnc, r4_tensorAncVec, Matrix.of_apply]
  have heq : ∀ j : Qubits a,
      ρ (i₁, fun i => Fin.append y₁ j (Fin.castAdd a i))
        (i₂, fun i => Fin.append y₂ j (Fin.castAdd a i)) *
        χ (fun k => Fin.append y₁ j (Fin.natAdd n k)) *
        star (χ (fun k => Fin.append y₂ j (Fin.natAdd n k))) =
      ρ (i₁, y₁) (i₂, y₂) * (χ j * star (χ j)) := by
    intro j
    have hy1 : (fun i => Fin.append y₁ j (Fin.castAdd a i)) = y₁ := funext fun i => Fin.append_left y₁ j i
    have hy2 : (fun i => Fin.append y₂ j (Fin.castAdd a i)) = y₂ := funext fun i => Fin.append_left y₂ j i
    have hj1 : (fun k => Fin.append y₁ j (Fin.natAdd n k)) = j := funext fun k => Fin.append_right y₁ j k
    have hj2 : (fun k => Fin.append y₂ j (Fin.natAdd n k)) = j := funext fun k => Fin.append_right y₂ j k
    rw [hy1, hy2, hj1, hj2, mul_assoc]
  simp_rw [heq, ← Finset.mul_sum, hsum, mul_one]

private noncomputable def r4_syncBankBelow (n d a_raw a_P m_ref : ℕ) (bank' : r4_Bank d) :
    (k : ℕ) → k + 1 < d →
    Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ →
    Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ
  | 0, _, σ => σ
  | k + 1, hk, σ =>
      let v : Fin d := ⟨k + 2, hk⟩
      r4_traceAndSetWire (r4_spareWire n d a_raw a_P v) (r4_bankVec d bank' v)
        (r4_syncBankBelow n d a_raw a_P m_ref bank' k (by omega) σ)

private theorem r4_syncBankBelow_add (n d a_raw a_P m_ref : ℕ) (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d) (X Y : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk (X + Y) =
        r4_syncBankBelow n d a_raw a_P m_ref bank' k hk X +
          r4_syncBankBelow n d a_raw a_P m_ref bank' k hk Y
  | 0, _, _, _ => rfl
  | k + 1, hk, X, Y => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_add n d a_raw a_P m_ref bank' k (by omega) X Y,
        r4s2_traceAndSetWire_add]

private theorem r4_syncBankBelow_smul (n d a_raw a_P m_ref : ℕ) (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d) (c : ℂ) (X : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
      (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk (c • X) =
        c • r4_syncBankBelow n d a_raw a_P m_ref bank' k hk X
  | 0, _, _, _ => rfl
  | k + 1, hk, c, X => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_smul n d a_raw a_P m_ref bank' k (by omega) c X,
        r4s2_traceAndSetWire_smul]

private theorem r4_syncBankBelow_comm_embedOp
    {r n d a_raw a_P m_ref : ℕ} (M : Matrix (Qubits r) (Qubits r) ℂ)
    (w : Fin r ↪ Fin (r4_N n d a_raw a_P)) (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, 2 ≤ v.1 → v.1 ≤ k + 1 → r4_spareWire n d a_raw a_P v ∉ Set.range w) →
      ∀ (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk (r4_unitConj (embedOp M w) σ) =
        r4_unitConj (embedOp M w) (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, _, _ => rfl
  | k + 1, hk, hw, σ => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_comm_embedOp M w bank' k (by omega)
        (fun v hv1 hv2 => hw v hv1 (by omega)) σ]
      exact (r4s2_traceAndSetWire_unitConj_embedOp M w
        (hw ⟨k + 2, hk⟩ (by simp) (by simp)) _ _).symm

private theorem r4_syncBankBelow_comm_proj
    {n d a_raw a_P m_ref : ℕ} (q : Fin (r4_N n d a_raw a_P)) (b : Bool) (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, 2 ≤ v.1 → v.1 ≤ k + 1 → q ≠ r4_spareWire n d a_raw a_P v) →
      ∀ (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk
          (r4_unitConj (AdaptiveCircuit.proj q b) σ) =
        r4_unitConj (AdaptiveCircuit.proj q b)
          (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, _, _ => rfl
  | k + 1, hk, hq, σ => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_comm_proj q b bank' k (by omega)
        (fun v hv1 hv2 => hq v hv1 (by omega)) σ]
      exact (r4s2_traceAndSetWire_unitConj_proj
        (hq ⟨k + 2, hk⟩ (by simp) (by simp)).symm b _ _).symm

private theorem r4_syncBankBelow_comm_wire (n d a_raw a_P m_ref : ℕ)
    {q : Fin (r4_N n d a_raw a_P)} (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, 2 ≤ v.1 → v.1 ≤ k + 1 → q ≠ r4_spareWire n d a_raw a_P v) →
      ∀ (uvec : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk (r4_traceAndSetWire q uvec σ) =
        r4_traceAndSetWire q uvec (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, _, _, _ => rfl
  | k + 1, hk, hq, uvec, σ => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_comm_wire n d a_raw a_P m_ref bank' k (by omega)
        (fun v hv1 hv2 => hq v hv1 (by omega)) uvec σ]
      exact r4s2_traceAndSetWire_comm (hq ⟨k + 2, hk⟩ (by simp) (by simp)).symm _ uvec _

private theorem r4_syncBankBelow_comm_traceAndSetAll (n d a_raw a_P m_ref : ℕ)
    (bank' : r4_Bank d) (r_cnt : ℕ) (w : Fin r_cnt → Fin (r4_N n d a_raw a_P))
    (uvec : Bool → ℂ) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ (r : Fin r_cnt) (v : Fin d), 2 ≤ v.1 → v.1 ≤ k + 1 → w r ≠ r4_spareWire n d a_raw a_P v) →
      ∀ (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_traceAndSetAll r_cnt w uvec (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ) =
        r4_syncBankBelow n d a_raw a_P m_ref bank' k hk (r4_traceAndSetAll r_cnt w uvec σ) := by
  induction r_cnt with
  | zero =>
      intro k hk _ σ
      simp [r4_traceAndSetAll]
  | succ r₀ ih =>
      intro k hk hdisj σ
      dsimp only [r4_traceAndSetAll]
      rw [← r4_syncBankBelow_comm_wire n d a_raw a_P m_ref bank' k hk
        (fun v hv1 hv2 => hdisj (Fin.last r₀) v hv1 hv2) uvec σ]
      exact ih (fun r => w r.castSucc) k hk (fun r v hv1 hv2 => hdisj r.castSucc v hv1 hv2) _

private theorem r4_syncBankBelow_preserves_other_pure
    {n d a_raw a_P m_ref : ℕ} (bank' : r4_Bank d) {q : Fin (r4_N n d a_raw a_P)} :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, 2 ≤ v.1 → v.1 ≤ k + 1 → q ≠ r4_spareWire n d a_raw a_P v) →
      ∀ (uvec : Bool → ℂ)
      {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ},
      r4_HasPureWire q uvec σ →
      r4_HasPureWire q uvec (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, _, _, _, hp => hp
  | k + 1, hk, hq, uvec, σ, hp => by
      dsimp only [r4_syncBankBelow]
      have ih := r4_syncBankBelow_preserves_other_pure bank' k (by omega)
        (fun v hv1 hv2 => hq v hv1 (by omega)) uvec hp
      exact r4s2_hasPureWire_traceAndSet_other (hq ⟨k + 2, hk⟩ (by simp) (by simp)).symm _ _ ih

private theorem r4_syncBankBelow_partialTraceAnc
    {n d a_raw a_P m_ref : ℕ} (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d)
      (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      r4_partialTraceAnc (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ) = r4_partialTraceAnc σ
  | 0, _, _ => rfl
  | k + 1, hk, σ => by
      dsimp only [r4_syncBankBelow]
      change r4_partialTraceAnc
        (r4_traceAndSetWire (Fin.natAdd n (r4_copy2Emb d a_raw a_P (Fin.castAdd a_raw ⟨k + 2, hk⟩)))
          (r4_bankVec d bank' ⟨k + 2, hk⟩) _) = _
      rw [r4s2_partialTraceAnc_traceAndSetWire _ _ (r4_norm_sq_bankVec d bank' ⟨k + 2, hk⟩),
        r4_syncBankBelow_partialTraceAnc bank' k (by omega) σ]

private theorem r4_syncBankBelow_isDensityOperator
    {n d a_raw a_P m_ref : ℕ} (bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d)
      {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ},
      WildeQIT.IsDensityOperator σ →
      WildeQIT.IsDensityOperator (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, _, hσ => hσ
  | k + 1, hk, σ, hσ => by
      dsimp only [r4_syncBankBelow]
      exact r4s2_traceAndSetWire_isDensityOperator _ _ (r4_norm_sq_bankVec d bank' ⟨k + 2, hk⟩)
        (r4_syncBankBelow_isDensityOperator bank' k (by omega) hσ)

private theorem r4_syncBankBelow_of_hasAncStateLe
    {n d a_raw a_P m_ref : ℕ} (bank bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, 2 ≤ v.1 → v.1 ≤ k + 1 → bank' v = bank v) →
      ∀ {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ},
      r4_HasAncStateLe n d a_raw a_P (k + 1) bank σ →
      r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ = σ
  | 0, _, _, _, _ => rfl
  | k + 1, hk, hagree, σ, hanc => by
      dsimp only [r4_syncBankBelow]
      rw [r4_syncBankBelow_of_hasAncStateLe bank bank' k (by omega)
        (fun v hv1 hv2 => hagree v hv1 (by omega))
        (r4_HasAncStateLe_mono (by omega) hanc)]
      have heqb : bank' ⟨k + 2, hk⟩ = bank ⟨k + 2, hk⟩ := hagree ⟨k + 2, hk⟩ (by simp) (by simp)
      have hp := hanc.2.1 ⟨k + 2, hk⟩ (by simp)
      simpa [r4_HasPureWire, r4_bankVec, heqb] using hp

private theorem r4_syncBankBelow_preserves_HasAncStateLe
    {n d a_raw a_P m_ref : ℕ} (bank bank' : r4_Bank d) :
    ∀ (k : ℕ) (hk : k + 1 < d),
      (∀ v : Fin d, v.1 < 2 ∨ k + 1 < v.1 → bank' v = bank v) →
      ∀ {σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ},
      r4_HasAncStateLe n d a_raw a_P (d - 1) bank σ →
      r4_HasAncStateLe n d a_raw a_P (d - 1) bank'
        (r4_syncBankBelow n d a_raw a_P m_ref bank' k hk σ)
  | 0, _, hagree, σ, hanc => by
      dsimp only [r4_syncBankBelow]
      refine ⟨hanc.1, fun v hv => ?_, hanc.2.2⟩
      have heqb : bank' v = bank v := hagree v (by omega)
      simpa [r4_bankVec, heqb] using hanc.2.1 v hv
  | k + 1, hk, hagree, σ, hanc => by
      dsimp only [r4_syncBankBelow]
      let bank_mid : r4_Bank d := fun v => if 2 ≤ v.1 ∧ v.1 ≤ k + 1 then bank' v else bank v
      have hsync_eq : r4_syncBankBelow n d a_raw a_P m_ref bank' k (by omega) σ =
          r4_syncBankBelow n d a_raw a_P m_ref bank_mid k (by omega) σ := by
        have hgen : ∀ (j : ℕ) (hj : j + 1 < d), j ≤ k →
            r4_syncBankBelow n d a_raw a_P m_ref bank' j hj σ =
            r4_syncBankBelow n d a_raw a_P m_ref bank_mid j hj σ := by
          intro j hj hle
          induction j with
          | zero => rfl
          | succ j' ihj =>
              dsimp only [r4_syncBankBelow]
              rw [ihj (by omega) (by omega)]
              have hbm : bank_mid ⟨j' + 2, hj⟩ = bank' ⟨j' + 2, hj⟩ := by
                simp only [bank_mid]; rw [if_pos ⟨by omega, by omega⟩]
              simp [r4_bankVec, hbm]
        exact hgen k (by omega) le_rfl
      have hmid_anc : r4_HasAncStateLe n d a_raw a_P (d - 1) bank_mid
          (r4_syncBankBelow n d a_raw a_P m_ref bank' k (by omega) σ) := by
        rw [hsync_eq]
        exact r4_syncBankBelow_preserves_HasAncStateLe bank bank_mid k (by omega)
          (fun v hv => by dsimp only [bank_mid]; rw [if_neg (by omega)]) hanc
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht l => ?_⟩
      · exact r4s2_hasPureWire_traceAndSet_other
          (r4_catWire_ne_spareWire n d a_raw a_P v ⟨k + 2, hk⟩).symm _ _ (hmid_anc.1 v hv)
      · by_cases hveq : v.1 = k + 2
        · have hv_eq : v = ⟨k + 2, hk⟩ := Fin.ext hveq
          subst hv_eq
          exact r4s2_hasPureWire_traceAndSet_self _ _ (r4_norm_sq_bankVec d bank' ⟨k + 2, hk⟩) _
        · have hne_w : r4_spareWire n d a_raw a_P ⟨k + 2, hk⟩ ≠ r4_spareWire n d a_raw a_P v := by
            intro h; rw [r4_spareWire_inj] at h; exact hveq (by rw [← h])
          have heqb : bank_mid v = bank' v := by
            dsimp only [bank_mid]
            by_cases h1 : 2 ≤ v.1 ∧ v.1 ≤ k + 1
            · rw [if_pos h1]
            · rw [if_neg h1]; exact (hagree v (by omega)).symm
          have hp : r4_HasPureWire (r4_spareWire n d a_raw a_P v) (r4_bankVec d bank' v)
              (r4_syncBankBelow n d a_raw a_P m_ref bank' k (by omega) σ) := by
            simpa [r4_bankVec, heqb] using hmid_anc.2.1 v hv
          exact r4s2_hasPureWire_traceAndSet_other hne_w _ _ hp
      · exact r4s2_hasPureWire_traceAndSet_other
          (r4_spareWire_ne_scratchWire n d a_raw a_P ⟨k + 2, hk⟩ t l) _ _ (hmid_anc.2.2 t ht l)

open Classical in
private noncomputable def r4_compileRot
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (n d a_raw : ℕ) :
    (m : ℕ) → (hm : m + 2 < d) →
    (target : Fin (r4_N n d a_raw a_P)) →
    (htarg : r4_ValidTarget n d a_raw a_P (m + 2) target) →
    ℕ → r4_Bank d →
    (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
    AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)
  | _, _, _, _, 0, _, _ => .done
  | 0, hm, target, htarg, c' + 1, bank, cont =>
      let u : Fin d := ⟨2, hm⟩
      if bank u then
        let bank' := Function.update bank u false
        let hne := r4_targ_ne_spare n d a_raw a_P 2 target u (by simp [u]) htarg
        let w1 := r4_w1 (r4_spareWire n d a_raw a_P u)
        .gate (cnotApp r4s2_cnot_mem_cliffordTS target (r4_spareWire n d a_raw a_P u) hne)
          (.measure (r4_spareWire n d a_raw a_P u) fun out =>
            match out with
            | false => r4_prependCircuit (r4_liftCircuit w1 r4s2_resetFalseCirc) (cont c' bank')
            | true => r4_prependCircuit (r4_liftCircuit w1 r4s2_resetTrueCirc)
                (.gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS target) (cont c' bank')))
      else
        let bank_mid := Function.update bank u true
        let emb := r4_emb4P n d a_raw a_P u target htarg
        let w_scr : Fin a_P → Fin (r4_N n d a_raw a_P) := fun r => emb (Fin.natAdd 4 r)
        let oracle_s : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            .gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS w) (k₀ c₀ b₀)
        r4_inlineQuery P emb oracle_s c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P w_scr (cont c'' b''))
  | m' + 1, hm, target, htarg, c' + 1, bank, cont =>
      let u : Fin d := ⟨m' + 3, hm⟩
      if bank u then
        let bank' := Function.update bank u false
        let hne := r4_targ_ne_spare n d a_raw a_P (m' + 3) target u (by simp [u]) htarg
        let w1 := r4_w1 (r4_spareWire n d a_raw a_P u)
        let hm' : m' + 2 < d := by omega
        let htarg' := r4_ValidTarget_pred htarg
        .gate (cnotApp r4s2_cnot_mem_cliffordTS target (r4_spareWire n d a_raw a_P u) hne)
          (.measure (r4_spareWire n d a_raw a_P u) fun out =>
            match out with
            | false => r4_prependCircuit (r4_liftCircuit w1 r4s2_resetFalseCirc) (cont c' bank')
            | true => r4_prependCircuit (r4_liftCircuit w1 r4s2_resetTrueCirc)
                (r4_compileRot a_P P n d a_raw m' hm' target htarg' c' bank' cont))
      else
        let bank_mid := Function.update bank u true
        let emb := r4_emb4P n d a_raw a_P u target htarg
        let w_scr : Fin a_P → Fin (r4_N n d a_raw a_P) := fun r => emb (Fin.natAdd 4 r)
        let hm' : m' + 2 < d := by omega
        let oracle_rec : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            if hw : r4_ValidTarget n d a_raw a_P (m' + 2) w then
              r4_compileRot a_P P n d a_raw m' hm' w hw c₀ b₀ k₀
            else .done
        r4_inlineQuery P emb oracle_rec c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P w_scr (cont c'' b''))

open Classical in
private theorem r4_compileRot_maxCountIn
    (a_P : ℕ) (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (n d a_raw : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d)
      (target : Fin (r4_N n d a_raw a_P))
      (htarg : r4_ValidTarget n d a_raw a_P (m + 2) target)
      (c : ℕ) (bank : r4_Bank d)
      (cont : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
      (T_rem : ℕ),
      (∀ f' b', (cont f' b').maxCountIn {tGate} ≤ T_rem + 2 * (f' + r4_emptyCount b')) →
      (r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).maxCountIn {tGate} ≤
        T_rem + 2 * (c + r4_emptyCount bank)
  | m, hm, target, htarg, 0, bank, cont, T_rem, _ => by
      simp [r4_compileRot, AdaptiveCircuit.maxCountIn]
  | 0, hm, target, htarg, c' + 1, bank, cont, T_rem, hcont => by
      dsimp only [r4_compileRot]
      let u : Fin d := ⟨2, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        let bank' := Function.update bank u false
        have hemp : r4_emptyCount bank' = r4_emptyCount bank + 1 :=
          r4_emptyCount_update_false bank u hbank
        simp only [AdaptiveCircuit.maxCountIn]
        rw [if_neg (by simpa [cnotApp] using r4s2_cnot_ne_tGate), zero_add]
        rw [r4_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r4_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r4s2_resetFalseCirc_no_tGate g₀ hg₀)]
        rw [r4_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r4_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r4s2_resetTrueCirc_no_tGate g₀ hg₀)]
        simp only [AdaptiveCircuit.maxCountIn]
        have hs : (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS target).gate ∉ ({tGate} : Set Gate) := by
          simpa [app1, sGate] using r4s2_sGate_ne_tGate
        rw [if_neg hs, zero_add]
        have hc := hcont c' bank'
        dsimp only [bank', u] at hc hemp
        omega
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        have hemp : r4_emptyCount bank_mid + 1 = r4_emptyCount bank :=
          r4_emptyCount_update_true bank u hbf
        let oracle_s : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            AdaptiveCircuit.gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS w)
              (k₀ c₀ b₀)
        have horac : ∀ w (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (T_rem' : ℕ),
            (∀ c'' b'', (k₀ c'' b'').maxCountIn {tGate} ≤ T_rem' + 2 * (c'' + r4_emptyCount b'')) →
            (oracle_s w c' bank_mid k₀).maxCountIn {tGate} ≤
              T_rem' + 2 * (c' + r4_emptyCount bank_mid) := by
          intro w k₀ T_rem' hk₀
          dsimp only [oracle_s, AdaptiveCircuit.maxCountIn]
          have hs : (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS w).gate ∉ ({tGate} : Set Gate) := by
            simpa [app1, sGate] using r4s2_sGate_ne_tGate
          rw [if_neg hs, zero_add]
          exact hk₀ c' bank_mid
        have hres := r4_inlineQuery_budget1_maxCountIn P
          (r4_emb4P n d a_raw a_P u target htarg) oracle_s c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P
            (fun r => (r4_emb4P n d a_raw a_P u target htarg) (Fin.natAdd 4 r)) (cont c'' b''))
          (fun x b => 2 * (x + r4_emptyCount b)) horac 4 T_rem hP_budget
          (fun c'' b'' => by
            rw [r4_resetScratch_maxCountIn_tGate]
            exact hcont c'' b'')
        dsimp only [oracle_s, bank_mid, u] at hemp hres
        omega
  | m' + 1, hm, target, htarg, c' + 1, bank, cont, T_rem, hcont => by
      dsimp only [r4_compileRot]
      let u : Fin d := ⟨m' + 3, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        let bank' := Function.update bank u false
        have hemp : r4_emptyCount bank' = r4_emptyCount bank + 1 :=
          r4_emptyCount_update_false bank u hbank
        simp only [AdaptiveCircuit.maxCountIn]
        rw [if_neg (by simpa [cnotApp] using r4s2_cnot_ne_tGate), zero_add]
        rw [r4_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r4_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r4s2_resetFalseCirc_no_tGate g₀ hg₀)]
        rw [r4_prependCircuit_maxCountIn_of_disj {tGate} _ (fun g hg => by
          simp only [r4_liftCircuit, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          exact r4s2_resetTrueCirc_no_tGate g₀ hg₀)]
        have ih := r4_compileRot_maxCountIn a_P P hP_budget n d a_raw m' (by omega)
          target (r4_ValidTarget_pred htarg) c' bank' cont T_rem hcont
        have hc := hcont c' bank'
        dsimp only [bank', u] at hc ih hemp
        exact max_le (by omega) (by omega)
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        have hemp : r4_emptyCount bank_mid + 1 = r4_emptyCount bank :=
          r4_emptyCount_update_true bank u hbf
        let oracle_rec : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            if hw : r4_ValidTarget n d a_raw a_P (m' + 2) w then
              r4_compileRot a_P P n d a_raw m' (by omega) w hw c₀ b₀ k₀
            else .done
        have horac : ∀ w (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (T_rem' : ℕ),
            (∀ c'' b'', (k₀ c'' b'').maxCountIn {tGate} ≤ T_rem' + 2 * (c'' + r4_emptyCount b'')) →
            (oracle_rec w c' bank_mid k₀).maxCountIn {tGate} ≤
              T_rem' + 2 * (c' + r4_emptyCount bank_mid) := by
          intro w k₀ T_rem' hk₀
          dsimp only [oracle_rec]
          by_cases hw : r4_ValidTarget n d a_raw a_P (m' + 2) w
          · rw [dif_pos hw]
            exact r4_compileRot_maxCountIn a_P P hP_budget n d a_raw m' (by omega)
              w hw c' bank_mid k₀ T_rem' hk₀
          · rw [dif_neg hw]
            simp [AdaptiveCircuit.maxCountIn]
        have hres := r4_inlineQuery_budget1_maxCountIn P
          (r4_emb4P n d a_raw a_P u target htarg) oracle_rec c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P
            (fun r => (r4_emb4P n d a_raw a_P u target htarg) (Fin.natAdd 4 r)) (cont c'' b''))
          (fun x b => 2 * (x + r4_emptyCount b)) horac 4 T_rem hP_budget
          (fun c'' b'' => by
            rw [r4_resetScratch_maxCountIn_tGate]
            exact hcont c'' b'')
        dsimp only [oracle_rec, bank_mid, u] at hemp hres
        omega

open Classical in
private theorem r4_compileRot_maxGates
    (a_P : ℕ) (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (n d a_raw : ℕ) :
    let K_step : ℕ := max 5 (r4_hqMaxSteps P + 4 * a_P + 1)
    ∀ (m : ℕ) (hm : m + 2 < d)
      (target : Fin (r4_N n d a_raw a_P))
      (htarg : r4_ValidTarget n d a_raw a_P (m + 2) target)
      (c : ℕ) (bank : r4_Bank d)
      (cont : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
      (K_base : ℕ),
      (∀ f' b', (cont f' b').maxGates ≤ K_base + K_step * f') →
      (r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).maxGates ≤
        K_base + K_step * c
  | m, hm, target, htarg, 0, bank, cont, K_base, _ => by
      simp [r4_compileRot, AdaptiveCircuit.maxGates]
  | 0, hm, target, htarg, c' + 1, bank, cont, K_base, hcont => by
      dsimp only [r4_compileRot]
      let u : Fin d := ⟨2, hm⟩
      have hK5 : 5 ≤ max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := le_max_left _ _
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        let bank' := Function.update bank u false
        simp only [AdaptiveCircuit.maxGates, r4_prependCircuit_maxGates, r4_liftCircuit_size,
          r4s2_resetFalseCirc_size, r4s2_resetTrueCirc_size]
        have hc := hcont c' bank'
        dsimp only [bank', u] at hc
        have hmax : max (1 + (cont c' (Function.update bank ⟨2, hm⟩ false)).maxGates)
            (3 + (1 + (cont c' (Function.update bank ⟨2, hm⟩ false)).maxGates)) ≤
            4 + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c') :=
          max_le (by omega) (by omega)
        have hmul : max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * (c' + 1) =
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c' +
              max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := by ring
        omega
      · rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let oracle_s : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            AdaptiveCircuit.gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS w)
              (k₀ c₀ b₀)
        have horac : ∀ w (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (shift : ℕ),
            (∀ c'' b'', (k₀ c'' b'').maxGates ≤
              shift + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c'')) →
            (oracle_s w c' bank_mid k₀).maxGates ≤
              shift + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c') + 1 := by
          intro w k₀ shift hk₀
          dsimp only [oracle_s, AdaptiveCircuit.maxGates]
          have := hk₀ c' bank_mid
          omega
        have hres := r4_inlineQuery_budget1_maxGates P
          (r4_emb4P n d a_raw a_P u target htarg) oracle_s c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P
            (fun r => (r4_emb4P n d a_raw a_P u target htarg) (Fin.natAdd 4 r)) (cont c'' b''))
          (fun f' _ => K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * f')
          1 horac 4 (4 * a_P) hP_budget
          (fun c'' b'' => by
            rw [r4_resetScratch_maxGates]
            have hcc := hcont c'' b''
            omega)
        have hK_p : r4_hqMaxSteps P + 4 * a_P + 1 ≤
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := le_max_right _ _
        have hmul : max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * (c' + 1) =
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c' +
              max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := by ring
        dsimp only [oracle_s, bank_mid, u] at hres
        omega
  | m' + 1, hm, target, htarg, c' + 1, bank, cont, K_base, hcont => by
      dsimp only [r4_compileRot]
      let u : Fin d := ⟨m' + 3, hm⟩
      have hK5 : 5 ≤ max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := le_max_left _ _
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        let bank' := Function.update bank u false
        simp only [AdaptiveCircuit.maxGates, r4_prependCircuit_maxGates, r4_liftCircuit_size,
          r4s2_resetFalseCirc_size, r4s2_resetTrueCirc_size]
        have ih := r4_compileRot_maxGates a_P P hP_budget n d a_raw m' (by omega)
          target (r4_ValidTarget_pred htarg) c' bank' cont K_base hcont
        have hc := hcont c' bank'
        dsimp only [bank', u] at hc ih
        have hmax : max (1 + (cont c' (Function.update bank ⟨m' + 3, hm⟩ false)).maxGates)
            (3 + (r4_compileRot a_P P n d a_raw m' (by omega) target
              (r4_ValidTarget_pred htarg) c' (Function.update bank ⟨m' + 3, hm⟩ false) cont).maxGates) ≤
            3 + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c') :=
          max_le (by omega) (by omega)
        have hmul : max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * (c' + 1) =
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c' +
              max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := by ring
        omega
      · rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let oracle_rec : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            if hw : r4_ValidTarget n d a_raw a_P (m' + 2) w then
              r4_compileRot a_P P n d a_raw m' (by omega) w hw c₀ b₀ k₀
            else .done
        have horac : ∀ w (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (shift : ℕ),
            (∀ c'' b'', (k₀ c'' b'').maxGates ≤
              shift + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c'')) →
            (oracle_rec w c' bank_mid k₀).maxGates ≤
              shift + (K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c') + 1 := by
          intro w k₀ shift hk₀
          dsimp only [oracle_rec]
          by_cases hw : r4_ValidTarget n d a_raw a_P (m' + 2) w
          · rw [dif_pos hw]
            have ih := r4_compileRot_maxGates a_P P hP_budget n d a_raw m' (by omega)
              w hw c' bank_mid k₀ (shift + K_base) (fun f' b' => by
                have := hk₀ f' b'
                omega)
            omega
          · rw [dif_neg hw]
            simp [AdaptiveCircuit.maxGates]
        have hres := r4_inlineQuery_budget1_maxGates P
          (r4_emb4P n d a_raw a_P u target htarg) oracle_rec c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P
            (fun r => (r4_emb4P n d a_raw a_P u target htarg) (Fin.natAdd 4 r)) (cont c'' b''))
          (fun f' _ => K_base + max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * f')
          1 horac 4 (4 * a_P) hP_budget
          (fun c'' b'' => by
            rw [r4_resetScratch_maxGates]
            have hcc := hcont c'' b''
            omega)
        have hK_p : r4_hqMaxSteps P + 4 * a_P + 1 ≤
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := le_max_right _ _
        have hmul : max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * (c' + 1) =
            max 5 (r4_hqMaxSteps P + 4 * a_P + 1) * c' +
              max 5 (r4_hqMaxSteps P + 4 * a_P + 1) := by ring
        dsimp only [oracle_rec, bank_mid, u] at hres
        omega

private noncomputable def r4_binomErr (q R : ℕ) : ℝ :=
  2 * ((∑ k ∈ Finset.range R, (q.choose k : ℝ)) / (2 : ℝ) ^ q)

private theorem r4_binomErr_nonneg (q R : ℕ) : 0 ≤ r4_binomErr q R := by
  dsimp only [r4_binomErr]; positivity

private theorem r4_binomErr_mono_right (q : ℕ) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    r4_binomErr q R₁ ≤ r4_binomErr q R₂ := by
  dsimp only [r4_binomErr]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) (fun _ _ _ => by positivity)

private theorem r4_binomErr_le_two (q R : ℕ) : r4_binomErr q R ≤ 2 := by
  dsimp only [r4_binomErr]
  have hle : (∑ k ∈ Finset.range R, (q.choose k : ℝ)) ≤ (2 : ℝ) ^ q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range R) (fun k => k ≤ q)]
    have h1 : (∑ k ∈ (Finset.range R).filter (fun k => k ≤ q), (q.choose k : ℝ)) ≤
        ∑ k ∈ Finset.range (q + 1), (q.choose k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
    have h2 : (∑ k ∈ (Finset.range R).filter (fun k => ¬ k ≤ q), (q.choose k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter] at hk
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk.2)]
    have hsum : (∑ k ∈ Finset.range (q + 1), (q.choose k : ℝ)) = (2 : ℝ) ^ q := by
      exact_mod_cast Nat.sum_range_choose q
    linarith
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hdiv : (∑ k ∈ Finset.range R, (q.choose k : ℝ)) / (2 : ℝ) ^ q ≤ 1 :=
    (div_le_one h2q).mpr hle
  linarith

private theorem r4_binomErr_zero_fuel (R : ℕ) : r4_binomErr 0 (R + 1) = 2 := by
  dsimp only [r4_binomErr]
  rw [Finset.sum_range_succ']
  have hzero : (∑ k ∈ Finset.range R, ((0 : ℕ).choose (k + 1) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Nat.choose_eq_zero_of_lt]
  rw [hzero, Nat.choose_zero_right]
  norm_num

private theorem r4_binomErr_pascal (q R : ℕ) :
    (1 / 2 : ℝ) * r4_binomErr q R + (1 / 2 : ℝ) * r4_binomErr q (R + 1) =
      r4_binomErr (q + 1) (R + 1) := by
  dsimp only [r4_binomErr]
  have hsplit : (∑ k ∈ Finset.range (R + 1), (q.choose k : ℝ)) =
      (q.choose 0 : ℝ) + ∑ k ∈ Finset.range R, (q.choose (k + 1) : ℝ) := by
    rw [Finset.sum_range_succ', add_comm]
  have hcomb : (∑ k ∈ Finset.range R, (q.choose k : ℝ)) +
        ∑ k ∈ Finset.range (R + 1), (q.choose k : ℝ) =
      ∑ k ∈ Finset.range (R + 1), ((q + 1).choose k : ℝ) := by
    rw [hsplit]
    have hsucc : (∑ k ∈ Finset.range R, (q.choose k : ℝ)) +
          ∑ k ∈ Finset.range R, (q.choose (k + 1) : ℝ) =
        ∑ k ∈ Finset.range R, ((q + 1).choose (k + 1) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact_mod_cast (Nat.choose_succ_succ q k).symm
    have h0 : (q.choose 0 : ℝ) = ((q + 1).choose 0 : ℝ) := by simp
    calc (∑ k ∈ Finset.range R, (q.choose k : ℝ)) +
          ((q.choose 0 : ℝ) + ∑ k ∈ Finset.range R, (q.choose (k + 1) : ℝ))
        = (q.choose 0 : ℝ) + ((∑ k ∈ Finset.range R, (q.choose k : ℝ)) +
            ∑ k ∈ Finset.range R, (q.choose (k + 1) : ℝ)) := by ring
      _ = ((q + 1).choose 0 : ℝ) + ∑ k ∈ Finset.range R, ((q + 1).choose (k + 1) : ℝ) := by
          rw [h0, hsucc]
      _ = ∑ k ∈ Finset.range (R + 1), ((q + 1).choose k : ℝ) := by
          rw [Finset.sum_range_succ', add_comm]
  have hpow : (2 : ℝ) ^ (q + 1) = 2 * (2 : ℝ) ^ q := by rw [pow_succ']
  rw [hpow, ← hcomb]
  ring

private noncomputable def r4_abortProb (d : ℕ) : (m c : ℕ) → r4_Bank d → ℝ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | m' + 1, c' + 1, bank =>
      if h : m' + 3 < d then
        let u : Fin d := ⟨m' + 3, h⟩
        if bank u then (1 / 2 : ℝ) * r4_abortProb d m' c' (Function.update bank u false)
        else r4_abortProb d m' c' (Function.update bank u true)
      else 1

private noncomputable def r4_rotOutcome (d : ℕ) : (m c : ℕ) → r4_Bank d → List (ℝ × ℕ × r4_Bank d)
  | _, 0, _ => []
  | 0, c' + 1, bank =>
      if h : 2 < d then
        let u : Fin d := ⟨2, h⟩
        if bank u then [(1, c', Function.update bank u false)]
        else [(1, c', Function.update bank u true)]
      else []
  | m' + 1, c' + 1, bank =>
      if h : m' + 3 < d then
        let u : Fin d := ⟨m' + 3, h⟩
        if bank u then
          let bank' := Function.update bank u false
          (1 / 2, c', bank') :: (r4_rotOutcome d m' c' bank').map fun e => (e.1 / 2, e.2)
        else r4_rotOutcome d m' c' (Function.update bank u true)
      else []

private lemma r4_abortProb_nonneg (d : ℕ) :
    ∀ (m c : ℕ) (bank : r4_Bank d), 0 ≤ r4_abortProb d m c bank
  | _, 0, _ => by simp [r4_abortProb]
  | 0, _ + 1, _ => by simp [r4_abortProb]
  | m' + 1, c' + 1, bank => by
      dsimp only [r4_abortProb]
      split_ifs
      · exact mul_nonneg (by norm_num) (r4_abortProb_nonneg d m' c' _)
      · exact r4_abortProb_nonneg d m' c' _
      · norm_num

private lemma r4_rotOutcome_nonneg (d : ℕ) :
    ∀ (m c : ℕ) (bank : r4_Bank d) (e : ℝ × ℕ × r4_Bank d),
      e ∈ r4_rotOutcome d m c bank → 0 ≤ e.1
  | _, 0, _, e, he => by simp [r4_rotOutcome] at he
  | 0, _ + 1, bank, e, he => by
      dsimp only [r4_rotOutcome] at he
      split_ifs at he
      · simp at he; rcases he with rfl; norm_num
      · simp at he; rcases he with rfl; norm_num
      · simp at he
  | m' + 1, c' + 1, bank, e, he => by
      dsimp only [r4_rotOutcome] at he
      split_ifs at he
      · simp only [List.mem_cons, List.mem_map] at he
        rcases he with rfl | ⟨e', he', rfl⟩
        · norm_num
        · exact div_nonneg (r4_rotOutcome_nonneg d m' c' _ e' he') (by norm_num)
      · exact r4_rotOutcome_nonneg d m' c' _ e he
      · simp at he

private lemma r4_rotOutcome_sum_one (d : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d) (c : ℕ) (bank : r4_Bank d),
      r4_abortProb d m c bank + ((r4_rotOutcome d m c bank).map Prod.fst).sum = 1
  | _, _, 0, _ => by simp [r4_abortProb, r4_rotOutcome]
  | 0, hm, c' + 1, bank => by
      dsimp only [r4_abortProb, r4_rotOutcome]
      rw [dif_pos hm]
      split_ifs <;> simp
  | m' + 1, hm, c' + 1, bank => by
      dsimp only [r4_abortProb, r4_rotOutcome]
      rw [dif_pos hm]
      split_ifs
      · have ih := r4_rotOutcome_sum_one d m' (by omega) c' (Function.update bank ⟨m' + 3, hm⟩ false)
        simp only [List.map_cons, List.sum_cons, List.map_map]
        have hsum : ((r4_rotOutcome d m' c' (Function.update bank ⟨m' + 3, hm⟩ false)).map
            (Prod.fst ∘ fun e => (e.1 / 2, e.2))).sum =
            ((r4_rotOutcome d m' c' (Function.update bank ⟨m' + 3, hm⟩ false)).map Prod.fst).sum / 2 := by
          clear ih
          induction r4_rotOutcome d m' c' (Function.update bank ⟨m' + 3, hm⟩ false) with
          | nil => simp
          | cons x xs ihxs => simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihxs]; ring
        rw [hsum]
        linarith
      · exact r4_rotOutcome_sum_one d m' (by omega) c' (Function.update bank ⟨m' + 3, hm⟩ true)

private lemma r4_rotOutcome_props (d : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d) (c : ℕ) (bank : r4_Bank d) (e : ℝ × ℕ × r4_Bank d),
      e ∈ r4_rotOutcome d m c bank →
      e.2.1 ≤ c ∧ ∀ v : Fin d, v.1 < 2 ∨ m + 2 < v.1 → e.2.2 v = bank v
  | _, _, 0, _, e, he => by simp [r4_rotOutcome] at he
  | 0, hm, c' + 1, bank, e, he => by
      dsimp only [r4_rotOutcome] at he
      rw [dif_pos hm] at he
      split_ifs at he
      · simp only [List.mem_singleton] at he
        subst he
        refine ⟨Nat.le_succ c', fun v hv => ?_⟩
        have hne : v ≠ ⟨2, hm⟩ := by intro h; subst h; simp at hv
        exact Function.update_of_ne hne false bank
      · simp only [List.mem_singleton] at he
        subst he
        refine ⟨Nat.le_succ c', fun v hv => ?_⟩
        have hne : v ≠ ⟨2, hm⟩ := by intro h; subst h; simp at hv
        exact Function.update_of_ne hne true bank
  | m' + 1, hm, c' + 1, bank, e, he => by
      dsimp only [r4_rotOutcome] at he
      rw [dif_pos hm] at he
      split_ifs at he
      · simp only [List.mem_cons, List.mem_map] at he
        rcases he with rfl | ⟨e', he', rfl⟩
        · refine ⟨Nat.le_succ c', fun v hv => ?_⟩
          have hne : v ≠ ⟨m' + 3, hm⟩ := by intro h; subst h; simp at hv
          exact Function.update_of_ne hne false bank
        · have ih := r4_rotOutcome_props d m' (by omega) c'
            (Function.update bank ⟨m' + 3, hm⟩ false) e' he'
          refine ⟨le_trans ih.1 (Nat.le_succ c'), fun v hv => ?_⟩
          rw [ih.2 v (by omega)]
          have hne : v ≠ ⟨m' + 3, hm⟩ := by intro h; subst h; simp at hv
          exact Function.update_of_ne hne false bank
      · have ih := r4_rotOutcome_props d m' (by omega) c'
          (Function.update bank ⟨m' + 3, hm⟩ true) e he
        refine ⟨le_trans ih.1 (Nat.le_succ c'), fun v hv => ?_⟩
        rw [ih.2 v (by omega)]
        have hne : v ≠ ⟨m' + 3, hm⟩ := by intro h; subst h; simp at hv
        exact Function.update_of_ne hne true bank

private lemma r4_errBound_le_binomErr (d : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d) (c : ℕ) (bank : r4_Bank d) (R : ℕ),
      2 * r4_abortProb d m c bank +
        ((r4_rotOutcome d m c bank).map fun e =>
          e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum ≤
        r4_binomErr ((c - r4_emptyCount bank) / 2) (R + 1)
  | _, _, 0, bank, R => by
      simp [r4_abortProb, r4_rotOutcome, r4_binomErr_zero_fuel]
  | 0, hm, c' + 1, bank, R => by
      dsimp only [r4_abortProb, r4_rotOutcome]
      rw [dif_pos hm]
      let u : Fin d := ⟨2, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mul_zero, zero_add, one_mul]
        have hemp : r4_emptyCount (Function.update bank u false) = r4_emptyCount bank + 1 :=
          r4_emptyCount_update_false bank u hbank
        rw [hemp]
        by_cases hge : r4_emptyCount bank + 2 ≤ c' + 1
        · have hsub : (c' + 1 - r4_emptyCount bank) / 2 =
              (c' - (r4_emptyCount bank + 1)) / 2 + 1 := by omega
          rw [hsub]
          have h1 := r4_binomErr_mono_right ((c' - (r4_emptyCount bank + 1)) / 2) (Nat.le_succ R)
          have hp := r4_binomErr_pascal ((c' - (r4_emptyCount bank + 1)) / 2) R
          linarith
        · have h0 : (c' + 1 - r4_emptyCount bank) / 2 = 0 := by omega
          rw [h0, r4_binomErr_zero_fuel]
          exact r4_binomErr_le_two _ _
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mul_zero, zero_add, one_mul]
        have hemp : r4_emptyCount (Function.update bank u true) + 1 = r4_emptyCount bank :=
          r4_emptyCount_update_true bank u hbf
        have hpos : 1 ≤ r4_emptyCount bank := r4_emptyCount_pos_of_false bank u hbf
        have hsub : c' - r4_emptyCount (Function.update bank u true) =
            c' + 1 - r4_emptyCount bank := by omega
        rw [hsub]
        exact r4_binomErr_mono_right _ (Nat.le_succ R)
  | m' + 1, hm, c' + 1, bank, R => by
      dsimp only [r4_abortProb, r4_rotOutcome]
      simp_rw [dif_pos hm]
      let u : Fin d := ⟨m' + 3, hm⟩
      by_cases hbank : bank u = true
      · simp only [show bank ⟨m' + 3, hm⟩ = true from hbank, ↓reduceIte]
        let bank' := Function.update bank u false
        have hemp : r4_emptyCount bank' = r4_emptyCount bank + 1 :=
          r4_emptyCount_update_false bank u hbank
        have ih := r4_errBound_le_binomErr d m' (by omega) c' bank' R
        simp only [List.map_cons, List.sum_cons, List.map_map]
        have hsum_half :
            ((r4_rotOutcome d m' c' bank').map
              ((fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R) ∘
                fun e => (e.1 / 2, e.2))).sum =
            ((r4_rotOutcome d m' c' bank').map
              fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum / 2 := by
          clear ih
          induction r4_rotOutcome d m' c' bank' with
          | nil => simp
          | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihxs]
              ring
        rw [hsum_half]
        have hcomb :
            2 * ((1 / 2 : ℝ) * r4_abortProb d m' c' bank') +
              ((1 / 2 : ℝ) * r4_binomErr ((c' - r4_emptyCount bank') / 2) R +
                ((r4_rotOutcome d m' c' bank').map
                  fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum / 2) ≤
            (1 / 2 : ℝ) * r4_binomErr ((c' - r4_emptyCount bank') / 2) R +
              (1 / 2 : ℝ) * r4_binomErr ((c' - r4_emptyCount bank') / 2) (R + 1) := by
          linarith
        refine le_trans hcomb ?_
        rw [hemp]
        by_cases hge : r4_emptyCount bank + 2 ≤ c' + 1
        · have hsub : (c' + 1 - r4_emptyCount bank) / 2 =
              (c' - (r4_emptyCount bank + 1)) / 2 + 1 := by omega
          rw [hsub, r4_binomErr_pascal]
        · have h0 : (c' + 1 - r4_emptyCount bank) / 2 = 0 := by omega
          rw [h0, r4_binomErr_zero_fuel]
          have h1 := r4_binomErr_le_two ((c' - (r4_emptyCount bank + 1)) / 2) R
          have h2 := r4_binomErr_le_two ((c' - (r4_emptyCount bank + 1)) / 2) (R + 1)
          linarith
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        simp only [show bank ⟨m' + 3, hm⟩ = false from hbf, Bool.false_eq_true, ↓reduceIte]
        let bank_mid := Function.update bank u true
        have hemp : r4_emptyCount bank_mid + 1 = r4_emptyCount bank :=
          r4_emptyCount_update_true bank u hbf
        have hpos : 1 ≤ r4_emptyCount bank := r4_emptyCount_pos_of_false bank u hbf
        have ih := r4_errBound_le_binomErr d m' (by omega) c' bank_mid R
        have hsub : c' - r4_emptyCount bank_mid = c' + 1 - r4_emptyCount bank := by omega
        dsimp only [bank_mid, u] at ih hsub
        rwa [hsub] at ih

open Classical in
private theorem r4_compileRot_decomp
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    (n d a_raw : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d)
      (target : Fin (r4_N n d a_raw a_P))
      (htarg : r4_ValidTarget n d a_raw a_P (m + 2) target)
      (c : ℕ) (bank : r4_Bank d)
      (cont : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
      (m_ref : ℕ)
      (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
      WildeQIT.IsDensityOperator σ →
      r4_HasAncStateLe n d a_raw a_P (m + 2) bank σ →
      ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
        (r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).channelRef m_ref σ =
          (r4_abortProb d m c bank : ℂ) • σ_err +
            ((r4_rotOutcome d m c bank).map fun e =>
              (e.1 : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
                  (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))).sum
  | m, hm, target, htarg, 0, bank, cont, m_ref, σ, hσ, _ => by
      refine ⟨σ, hσ, ?_⟩
      simp [r4_compileRot, r4_abortProb, r4_rotOutcome,
        AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
  | 0, hm, target, htarg, c' + 1, bank, cont, m_ref, σ, hσ, hanc => by
      dsimp only [r4_compileRot, r4_abortProb, r4_rotOutcome]
      rw [dif_pos hm]
      let u : Fin d := ⟨2, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        let bank' := Function.update bank u false
        have hne := r4_targ_ne_spare n d a_raw a_P 2 target u (by simp [u]) htarg
        have hpure_u : r4_HasPureWire (r4_spareWire n d a_raw a_P u) (resourceVec (r4_θ 2)) σ := by
          have h := hanc.2.1 u (by simp [u])
          dsimp only [r4_bankVec] at h
          rw [hbank, if_pos rfl] at h
          exact h
        have hst := r4s2_stateInjection_step (r4_N n d a_raw a_P) m_ref target
          (r4_spareWire n d a_raw a_P u) hne (r4_θ 2) σ hpure_u
        dsimp only at hst
        have hsync_eq :
            r4_syncBankBelow n d a_raw a_P m_ref bank' 1 hm σ =
            r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ := by
          dsimp only [r4_syncBankBelow, r4_bankVec]
          have hbu : bank' u = false := Function.update_self u false bank
          simpa [u, bank', hbu]
        let σ_F := r4_unitConj (r4_rotOnWire (r4_θ 2) target)
          (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ)
        let σ_T := r4_unitConj (r4_rotOnWire (Real.pi / 2) target)
          (r4_unitConj (r4_rotOnWire (-r4_θ 2) target)
            (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ))
        have hσ_T_eq : σ_T = σ_F := by
          dsimp only [σ_T, σ_F]
          rw [← r4s2_unitConj_mul]
          have hpi : Real.pi / 2 = r4_θ 1 := by simp [r4_θ]
          rw [hpi, r4_rotOnWire_two_add_neg 1 target]
        refine ⟨σ, hσ, ?_⟩
        rw [r4s2_channelRef_gate, r4s2_channelRef_measure,
          r4s2_channelRef_prependCircuit, r4s2_channelRef_prependCircuit,
          r4s2_channelRef_gate, r4s1_liftCircuit_unitary, r4s1_liftCircuit_unitary]
        dsimp only [r4_w1]
        rw [hst.1, hst.2, r4s2_channelRef_smul]
        have hS_gate : r4_unitConj
            (embedOp (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS target).gate.mat
              (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS target).wires)
            (((1 / 2 : ℝ) : ℂ) • r4_unitConj (r4_rotOnWire (-r4_θ 2) target)
              (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ)) =
            ((1 / 2 : ℝ) : ℂ) • σ_T := by
          simp only [r4_unitConj, Matrix.mul_smul, Matrix.smul_mul, σ_T, r4_rotOnWire, app1]
        rw [hS_gate, r4s2_channelRef_smul, hσ_T_eq]
        rw [← add_smul]
        have hhalf : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
        rw [hhalf, ← hsync_eq]
        have hb2 : bank ⟨2, hm⟩ = true := hbank
        simp [hb2, bank', u]
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let emb := r4_emb4P n d a_raw a_P u target htarg
        let w_scr : Fin a_P → Fin (r4_N n d a_raw a_P) := fun r => emb (Fin.natAdd 4 r)
        let oracle_s : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w c₀ b₀ k₀ =>
            AdaptiveCircuit.gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS w)
              (k₀ c₀ b₀)
        have horac : ∀ (w : Fin (4 + a_P))
            (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (σ₀ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
              (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
            WildeQIT.IsDensityOperator σ₀ → True →
            ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
              (oracle_s (emb w) c' bank_mid k₀).channelRef m_ref σ₀ =
                ((0 : ℝ) : ℂ) • σ_err +
                  (([((1 : ℝ), c', bank_mid)]).map fun e => (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                    (r4_unitConj (r4_rotOnWire (2 * r4_θ 2) (emb w)) σ₀)).sum := by
          intro w k₀ σ₀ hσ₀ _
          refine ⟨σ₀, hσ₀, ?_⟩
          dsimp only [oracle_s]
          rw [r4s2_channelRef_gate]
          have h2θ : 2 * r4_θ 2 = Real.pi / 2 := by simp [r4_θ]; ring
          rw [h2θ]
          simp [r4_rotOnWire, app1]
        obtain ⟨σ_err, hσ_err, hdec⟩ := r4_inlineQuery_budget1_decomp P emb oracle_s c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P w_scr (cont c'' b''))
          (r4_θ 2) (0 : ℝ) [((1 : ℝ), c', bank_mid)] (fun _ X => X)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
          horac 4 hP_budget σ hσ trivial
        refine ⟨σ_err, hσ_err, ?_⟩
        dsimp only [emb, w_scr, oracle_s, bank_mid, u] at hdec
        rw [hdec]
        have hb2 : bank ⟨2, hm⟩ = false := hbf
        simp only [hb2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero,
          Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, zero_add]
        rw [r4_resetScratch_channelRef]
        have h0 : r4_HasPureWire (emb 0) (resourceVec (r4_θ 2)) σ := by
          simpa [emb, u] using hanc.1 u (by simp [u])
        have h2 : r4_HasPureWire (emb 2) plusVec σ := by
          have h := hanc.2.1 u (by simp [u])
          dsimp only [r4_bankVec] at h
          rw [hbf] at h
          simpa [emb, u] using h
        have h3 : r4_HasPureWire (emb 3) (basisVec false) σ := by
          simpa [emb, u] using hanc.2.2 u (by simp [u]) ⟨0, Nat.add_pos_left Nat.one_pos a_P⟩
        have hscr : ∀ r : Fin a_P, r4_HasPureWire (emb (Fin.natAdd 4 r)) (basisVec false) σ := by
          intro r
          simpa [emb, u] using hanc.2.2 u (by simp [u]) ⟨1 + r.1, by omega⟩
        rw [r4_phaseHalving_wrapper a_P P hP_eq emb (r4_θ 2) σ h0 h2 h3 hscr]
        have hsync_eq :
            r4_syncBankBelow n d a_raw a_P m_ref bank_mid 1 hm σ =
            r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) (resourceVec (r4_θ 2)) σ := by
          dsimp only [r4_syncBankBelow, r4_bankVec]
          have hbu : bank_mid u = true := Function.update_self u true bank
          simpa [u, bank_mid, hbu]
        rw [r4_emb4P_1, r4_emb4P_2, hsync_eq]
  | m' + 1, hm, target, htarg, c' + 1, bank, cont, m_ref, σ, hσ, hanc => by
      dsimp only [r4_compileRot, r4_abortProb, r4_rotOutcome]
      simp_rw [dif_pos hm]
      let u : Fin d := ⟨m' + 3, hm⟩
      by_cases hbank : bank u = true
      · simp only [show bank ⟨m' + 3, hm⟩ = true from hbank, ↓reduceIte]
        let bank' := Function.update bank u false
        have hne := r4_targ_ne_spare n d a_raw a_P (m' + 3) target u (by simp [u]) htarg
        have hpure_u :
            r4_HasPureWire (r4_spareWire n d a_raw a_P u) (resourceVec (r4_θ (m' + 3))) σ := by
          have h := hanc.2.1 u (by simp [u])
          dsimp only [r4_bankVec] at h
          rw [hbank, if_pos rfl] at h
          exact h
        have hst := r4s2_stateInjection_step (r4_N n d a_raw a_P) m_ref target
          (r4_spareWire n d a_raw a_P u) hne (r4_θ (m' + 3)) σ hpure_u
        dsimp only at hst
        have hsync_F :
            r4_syncBankBelow n d a_raw a_P m_ref bank' (m' + 2) hm σ =
            r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ := by
          change r4_traceAndSetWire (r4_spareWire n d a_raw a_P ⟨m' + 3, hm⟩)
              (r4_bankVec d bank' ⟨m' + 3, hm⟩)
              (r4_syncBankBelow n d a_raw a_P m_ref bank' (m' + 1) (by omega) σ) = _
          rw [r4_syncBankBelow_of_hasAncStateLe bank bank' (m' + 1) (by omega)
            (fun v hv1 hv2 => by
              have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv2
              exact Function.update_of_ne hne_vu false bank)
            (r4_HasAncStateLe_mono (by omega) hanc)]
          have hbu : bank' u = false := Function.update_self u false bank
          simpa [u, r4_bankVec, bank', hbu]
        let σ_F := r4_unitConj (r4_rotOnWire (r4_θ (m' + 3)) target)
          (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ)
        let σ_T := r4_unitConj (r4_rotOnWire (-r4_θ (m' + 3)) target)
          (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ)
        have hσT_dens : WildeQIT.IsDensityOperator σ_T :=
          r4s2_unitConj_isDensityOperator
            (r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)) _)
            (r4s2_traceAndSetWire_isDensityOperator _ _ r4s2_norm_sq_plusVec hσ)
        have hσT_anc : r4_HasAncStateLe n d a_raw a_P (m' + 2) bank' σ_T := by
          have h1 : r4_HasAncStateLe n d a_raw a_P (m' + 2) bank'
              (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ) := by
            refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht k => ?_⟩
            · exact r4s2_hasPureWire_traceAndSet_other
                (r4_catWire_ne_spareWire n d a_raw a_P v u).symm _ _ (hanc.1 v (by omega))
            · have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
              have heqb : bank' v = bank v := Function.update_of_ne hne_vu false bank
              have hne_w : r4_spareWire n d a_raw a_P u ≠ r4_spareWire n d a_raw a_P v :=
                fun h => hne_vu ((r4_spareWire_inj n d a_raw a_P).mp h).symm
              simpa [r4_bankVec, heqb] using
                r4s2_hasPureWire_traceAndSet_other hne_w _ _ (hanc.2.1 v (by omega))
            · exact r4s2_hasPureWire_traceAndSet_other
                (r4_spareWire_ne_scratchWire n d a_raw a_P u t k) _ _ (hanc.2.2 t (by omega) k)
          refine r4_HasAncStateLe_unitConj_embedOp _ _
            (fun v hv => by
              rintro ⟨i, hi⟩
              change target = r4_catWire n d a_raw a_P v at hi
              exact htarg.1 v (by omega) hi)
            (fun v hv => by
              rintro ⟨i, hi⟩
              change target = r4_spareWire n d a_raw a_P v at hi
              exact htarg.2.1 v (by omega) hi)
            (fun t ht k => by
              rintro ⟨i, hi⟩
              change target = r4_scratchWire n d a_raw a_P t k at hi
              exact htarg.2.2 t (by omega) k hi)
            h1
        obtain ⟨σ_err, hσ_err, hsub⟩ := r4_compileRot_decomp a_P P hP_budget hP_eq n d a_raw
          m' (by omega) target (r4_ValidTarget_pred htarg) c' bank' cont m_ref σ_T hσT_dens hσT_anc
        refine ⟨σ_err, hσ_err, ?_⟩
        rw [r4s2_channelRef_gate, r4s2_channelRef_measure,
          r4s2_channelRef_prependCircuit, r4s2_channelRef_prependCircuit,
          r4s1_liftCircuit_unitary, r4s1_liftCircuit_unitary]
        dsimp only [r4_w1]
        rw [hst.1, hst.2, r4s2_channelRef_smul, r4s2_channelRef_smul]
        change ((1 / 2 : ℝ) : ℂ) • (cont c' bank').channelRef m_ref σ_F +
            ((1 / 2 : ℝ) : ℂ) • (r4_compileRot a_P P n d a_raw m' (by omega) target
              (r4_ValidTarget_pred htarg) c' bank' cont).channelRef m_ref σ_T = _
        rw [hsub, smul_add, smul_comm ((1 / 2 : ℝ) : ℂ) (r4_abortProb d m' c' bank' : ℂ) σ_err,
          r4_list_sum_map_smul]
        have hsync_mid : ∀ e ∈ r4_rotOutcome d m' c' bank',
            r4_unitConj (r4_rotOnWire (r4_θ (m' + 2)) target)
              (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega) σ_T) =
            r4_unitConj (r4_rotOnWire (r4_θ (m' + 3)) target)
              (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 2) hm σ) := by
          intro e he
          dsimp only [σ_T]
          have hcomm1 := r4_syncBankBelow_comm_embedOp
            (Gate.ofMatrix1 (rot (-r4_θ (m' + 3)))).mat (r4_w1 target) e.2.2 (m' + 1) (by omega)
            (fun v _ hv2 => by
              rintro ⟨i, hi⟩
              change target = r4_spareWire n d a_raw a_P v at hi
              exact htarg.2.1 v (by omega) hi)
            (r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec σ)
          have hrot_eq :
              r4_rotOnWire (-r4_θ (m' + 3)) target =
                embedOp (Gate.ofMatrix1 (rot (-r4_θ (m' + 3)))).mat (r4_w1 target) := rfl
          rw [hrot_eq, hcomm1, ← hrot_eq, ← r4s2_unitConj_mul]
          have hrot : r4_rotOnWire (r4_θ (m' + 2)) target *
              r4_rotOnWire (-r4_θ (m' + 3)) target =
              r4_rotOnWire (r4_θ (m' + 3)) target :=
            r4_rotOnWire_two_add_neg (m' + 2) target
          rw [hrot, r4_syncBankBelow_comm_wire n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega)
            (fun v _ hv2 => by
              intro h; rw [r4_spareWire_inj] at h; subst h; simp [u] at hv2)]
          congr 1
          change r4_traceAndSetWire (r4_spareWire n d a_raw a_P u) plusVec
              (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega) σ) =
            r4_traceAndSetWire (r4_spareWire n d a_raw a_P ⟨m' + 3, hm⟩)
              (r4_bankVec d e.2.2 ⟨m' + 3, hm⟩)
              (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega) σ)
          have he_prop := (r4_rotOutcome_props d m' (by omega) c' bank' e he).2 u (by right; simp [u])
          have hbu : e.2.2 u = false := by simpa [bank'] using he_prop
          simpa [u, r4_bankVec, hbu]
        have hmap_eq :
            ((r4_rotOutcome d m' c' bank').map fun x =>
              ((1 / 2 : ℝ) : ℂ) • ((x.1 : ℂ) • (cont x.2.1 x.2.2).channelRef m_ref
                (r4_unitConj (r4_rotOnWire (r4_θ (m' + 2)) target)
                  (r4_syncBankBelow n d a_raw a_P m_ref x.2.2 (m' + 1) (by omega) σ_T)))).sum =
            ((r4_rotOutcome d m' c' bank').map fun e =>
              ((e.1 / 2 : ℝ) : ℂ) • (cont e.2.1 e.2.2).channelRef m_ref
                (r4_unitConj (r4_rotOnWire (r4_θ (m' + 3)) target)
                  (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 2) hm σ))).sum := by
          congr 1
          refine List.map_congr_left fun e he => ?_
          rw [hsync_mid e he, smul_smul]
          congr 1
          push_cast; ring
        rw [hmap_eq]
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply]
        have hcast_half : (((1 / 2 : ℝ) * r4_abortProb d m' c' bank' : ℝ) : ℂ) =
            (r4_abortProb d m' c' bank' : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast_half, ← smul_smul]
        dsimp only [σ_F]
        rw [← hsync_F]
        dsimp only [bank', u]
        abel
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        simp only [show bank ⟨m' + 3, hm⟩ = false from hbf, Bool.false_eq_true, ↓reduceIte]
        let bank_mid := Function.update bank u true
        let emb := r4_emb4P n d a_raw a_P u target htarg
        let w_scr : Fin a_P → Fin (r4_N n d a_raw a_P) := fun r => emb (Fin.natAdd 4 r)
        have hdisj := r4_emb4P_disj n d a_raw a_P m' hm htarg
        have hInv_gate : ∀ (g : GateApp CliffordTS (4 + a_P))
            (X : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
              (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
            r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid X →
            r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid
              (r4_unitConj (embedOp g.gate.mat (g.wires.trans emb)) X) := by
          intro g X hX
          exact r4_HasAncStateLe_unitConj_embedOp g.gate.mat (g.wires.trans emb)
            (fun v hv => by rintro ⟨i, hi⟩; exact hdisj.1 v hv ⟨g.wires i, hi⟩)
            (fun v hv => by rintro ⟨i, hi⟩; exact hdisj.2.1 v hv ⟨g.wires i, hi⟩)
            (fun t ht k => by rintro ⟨i, hi⟩; exact hdisj.2.2 t ht k ⟨g.wires i, hi⟩) hX
        have hInv_proj : ∀ (q : Fin (4 + a_P)) (b : Bool) (p : ℝ)
            (X Y : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
              (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
            p ≠ 0 → r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid X →
            r4_unitConj (AdaptiveCircuit.proj (emb q) b) X = (p : ℂ) • Y →
            r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid Y := by
          intro q b p X Y hp hX hdec
          exact r4_HasAncStateLe_of_proj_smul (emb q) b hp
            (fun v hv h => hdisj.1 v hv ⟨q, h⟩)
            (fun v hv h => hdisj.2.1 v hv ⟨q, h⟩)
            (fun t ht k h => hdisj.2.2 t ht k ⟨q, h⟩) hX hdec
        let oracle_rec : Fin (r4_N n d a_raw a_P) → ℕ → r4_Bank d →
            (ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P)) →
            AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P) :=
          fun w₀ c₀ b₀ k₁ =>
            if hw : r4_ValidTarget n d a_raw a_P (m' + 2) w₀ then
              r4_compileRot a_P P n d a_raw m' (by omega) w₀ hw c₀ b₀ k₁
            else .done
        have horac : ∀ (w : Fin (4 + a_P))
            (k₀ : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
            (σ₀ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
              (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ),
            WildeQIT.IsDensityOperator σ₀ →
            r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid σ₀ →
            ∃ σ_err, WildeQIT.IsDensityOperator σ_err ∧
              (oracle_rec (emb w) c' bank_mid k₀).channelRef m_ref σ₀ =
              (r4_abortProb d m' c' bank_mid : ℂ) • σ_err +
                ((r4_rotOutcome d m' c' bank_mid).map fun e =>
                  (e.1 : ℂ) • (k₀ e.2.1 e.2.2).channelRef m_ref
                    (r4_unitConj (r4_rotOnWire (2 * r4_θ (m' + 3)) (emb w))
                      (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega) σ₀))).sum := by
          intro w k₀ σ₀ hσ₀ hX₀
          have hw := r4_ValidTarget_of_emb n d a_raw a_P m' hm htarg w
          dsimp only [oracle_rec]
          rw [dif_pos hw, r4_two_mul_θ_succ (m' + 2)]
          exact r4_compileRot_decomp a_P P hP_budget hP_eq n d a_raw
            m' (by omega) (emb w) hw c' bank_mid k₀ m_ref σ₀ hσ₀ hX₀
        have hanc_mid : r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid σ := by
          refine ⟨fun v hv => hanc.1 v (by omega), fun v hv => ?_,
            fun t ht k => hanc.2.2 t (by omega) k⟩
          have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
          have heqb : bank_mid v = bank v := Function.update_of_ne hne_vu true bank
          simpa [r4_bankVec, heqb] using hanc.2.1 v (by omega)
        obtain ⟨σ_err, hσ_err, hdec⟩ := r4_inlineQuery_budget1_decomp P emb oracle_rec c' bank_mid
          (fun c'' b'' => r4_resetScratch a_P w_scr (cont c'' b''))
          (r4_θ (m' + 3)) (r4_abortProb d m' c' bank_mid) (r4_rotOutcome d m' c' bank_mid)
          (fun b' X => r4_syncBankBelow n d a_raw a_P m_ref b' (m' + 1) (by omega) X)
          (fun b' X Y => r4_syncBankBelow_add n d a_raw a_P m_ref b' (m' + 1) (by omega) X Y)
          (fun b' c X => r4_syncBankBelow_smul n d a_raw a_P m_ref b' (m' + 1) (by omega) c X)
          (fun b' {r} M w X => r4_syncBankBelow_comm_embedOp M (w.trans emb) b' (m' + 1) (by omega)
            (fun v hv1 hv2 => by rintro ⟨i, hi⟩; exact hdisj.2.1 v hv2 ⟨w i, hi⟩) X)
          (fun b' q b X => r4_syncBankBelow_comm_proj (emb q) b b' (m' + 1) (by omega)
            (fun v hv1 hv2 h => hdisj.2.1 v hv2 ⟨q, h⟩) X)
          (r4_HasAncStateLe n d a_raw a_P (m' + 2) bank_mid)
          hInv_gate hInv_proj horac 4 hP_budget σ hσ hanc_mid
        refine ⟨σ_err, hσ_err, ?_⟩
        dsimp only [oracle_rec] at hdec
        rw [hdec]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        congr 1
        rw [r4_resetScratch_channelRef]
        congr 1
        have hw_disj : ∀ (r : Fin a_P) (v : Fin d), 2 ≤ v.1 → v.1 ≤ m' + 2 →
            w_scr r ≠ r4_spareWire n d a_raw a_P v := by
          intro r v _ hv2 h
          exact hdisj.2.1 v hv2 ⟨Fin.natAdd 4 r, h⟩
        rw [r4_syncBankBelow_comm_traceAndSetAll n d a_raw a_P m_ref e.2.2 a_P w_scr
          (basisVec false) (m' + 1) (by omega) hw_disj]
        have h0 : r4_HasPureWire (emb 0) (resourceVec (r4_θ (m' + 3))) σ := by
          simpa [emb, u] using hanc.1 u (by simp [u])
        have h2 : r4_HasPureWire (emb 2) plusVec σ := by
          have h := hanc.2.1 u (by simp [u])
          dsimp only [r4_bankVec] at h
          rw [hbf] at h
          simpa [emb, u] using h
        have h3 : r4_HasPureWire (emb 3) (basisVec false) σ := by
          simpa [emb, u] using hanc.2.2 u (by simp [u]) ⟨0, Nat.add_pos_left Nat.one_pos a_P⟩
        have hscr : ∀ r : Fin a_P, r4_HasPureWire (emb (Fin.natAdd 4 r)) (basisVec false) σ := by
          intro r
          simpa [emb, u] using hanc.2.2 u (by simp [u]) ⟨1 + r.1, by omega⟩
        rw [r4_phaseHalving_wrapper a_P P hP_eq emb (r4_θ (m' + 3)) σ h0 h2 h3 hscr]
        have hcomm_rot := r4_syncBankBelow_comm_embedOp
          (Gate.ofMatrix1 (rot (r4_θ (m' + 3)))).mat (r4_w1 target) e.2.2 (m' + 1) (by omega)
          (fun v _ hv2 => by
            rintro ⟨i, hi⟩
            change target = r4_spareWire n d a_raw a_P v at hi
            exact htarg.2.1 v (by omega) hi)
          (r4_traceAndSetWire (emb 2) (resourceVec (r4_θ (m' + 3))) σ)
        change r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega)
            (r4_unitConj (embedOp (Gate.ofMatrix1 (rot (r4_θ (m' + 3)))).mat (r4_w1 (emb 1)))
              (r4_traceAndSetWire (emb 2) (resourceVec (r4_θ (m' + 3))) σ)) = _
        rw [r4_emb4P_1, hcomm_rot, r4_emb4P_2]
        congr 1
        rw [r4_syncBankBelow_comm_wire n d a_raw a_P m_ref e.2.2 (m' + 1) (by omega)
          (fun v _ hv2 => by
            intro h; rw [r4_spareWire_inj] at h; subst h; simp [u] at hv2)]
        dsimp only [r4_syncBankBelow]
        have he_prop := (r4_rotOutcome_props d m' (by omega) c' bank_mid e he).2 u (by right; simp [u])
        have hbu : e.2.2 u = true := by
          have hbmu : bank_mid u = true := Function.update_self u true bank
          simpa [bank_mid, hbmu] using he_prop
        simpa [u, r4_bankVec, hbu]

private theorem r4_compileRot_close
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    (n d a_raw : ℕ) :
    ∀ (m : ℕ) (hm : m + 2 < d)
      (target : Fin (r4_N n d a_raw a_P))
      (htarg : r4_ValidTarget n d a_raw a_P (m + 2) target)
      (c : ℕ) (bank : r4_Bank d)
      (cont : ℕ → r4_Bank d → AdaptiveCircuit CliffordTS (r4_N n d a_raw a_P))
      (m_ref : ℕ)
      (σ : Matrix (Fin m_ref × Qubits (r4_N n d a_raw a_P))
        (Fin m_ref × Qubits (r4_N n d a_raw a_P)) ℂ)
      (target_mat : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ)
      (R : ℕ),
      WildeQIT.IsDensityOperator σ →
      r4_HasAncStateLe n d a_raw a_P (m + 2) bank σ →
      WildeQIT.IsDensityOperator target_mat →
      (∀ (f' : ℕ), f' ≤ c → ∀ (bank' : r4_Bank d),
        (∀ v : Fin d, v.1 < 2 ∨ m + 2 < v.1 → bank' v = bank v) →
        WildeQIT.traceDist
          (r4_partialTraceAnc ((cont f' bank').channelRef m_ref
            (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
              (r4_syncBankBelow n d a_raw a_P m_ref bank' (m + 1) hm σ))))
          target_mat ≤ r4_binomErr ((f' - r4_emptyCount bank') / 2) R) →
      WildeQIT.traceDist
        (r4_partialTraceAnc
          ((r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).channelRef m_ref σ))
        target_mat ≤ r4_binomErr ((c - r4_emptyCount bank) / 2) (R + 1) := by
  intro m hm target htarg c bank cont m_ref σ target_mat R hσ hanc htarg_dens hcont
  obtain ⟨σ_err, hσ_err, hdec⟩ :=
    r4_compileRot_decomp a_P P hP_budget hP_eq n d a_raw m hm target htarg c bank cont m_ref σ hσ hanc
  let p_abort := r4_abortProb d m c bank
  let D := r4_rotOutcome d m c bank
  have hp_nn : 0 ≤ p_abort := r4_abortProb_nonneg d m c bank
  have hsum1 : p_abort + (D.map Prod.fst).sum = 1 := r4_rotOutcome_sum_one d m hm c bank
  have hpt_out : r4_partialTraceAnc
      ((r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).channelRef m_ref σ) =
      (p_abort : ℂ) • r4_partialTraceAnc σ_err +
        (D.map fun e => (e.1 : ℂ) • r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ)))).sum := by
    rw [hdec, r4s1_partialTraceAnc_add, r4s1_partialTraceAnc_smul, r4s1_partialTraceAnc_list_sum,
      List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply, r4s1_partialTraceAnc_smul]
  have htarg_split : target_mat =
      (p_abort : ℂ) • target_mat + (D.map fun e => (e.1 : ℂ) • target_mat).sum := by
    have hsum_smul : (D.map fun e => (e.1 : ℂ) • target_mat).sum =
        (((D.map Prod.fst).sum : ℝ) : ℂ) • target_mat := by
      clear hsum1 hpt_out
      induction D with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih, Complex.ofReal_add, add_smul]
    rw [hsum_smul, ← add_smul, ← Complex.ofReal_add, hsum1, Complex.ofReal_one, one_smul]
  have hsub :
      r4_partialTraceAnc
        ((r4_compileRot a_P P n d a_raw m hm target htarg c bank cont).channelRef m_ref σ) - target_mat =
      (p_abort : ℂ) • (r4_partialTraceAnc σ_err - target_mat) +
        (D.map fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).sum := by
    conv_lhs => rw [hpt_out, htarg_split]
    have hsub_map := r4_list_map_sum_add D
      (fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
        (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
          (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat))
      (fun e => (e.1 : ℂ) • target_mat)
    have hsum_eq : (D.map fun e => (e.1 : ℂ) • r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
        (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
          (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ)))).sum =
        (D.map fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).sum +
        (D.map fun e => (e.1 : ℂ) • target_mat).sum := by
      rw [hsub_map]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      simp [smul_sub]
    rw [hsum_eq, smul_sub]
    abel
  have hHerm_err : (r4_partialTraceAnc σ_err - target_mat).IsHermitian :=
    (r4s1_isHermitian_partialTraceAnc hσ_err.1.isHermitian).sub htarg_dens.1.isHermitian
  have hHerm_elem : ∀ e ∈ D, ((e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
      (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
        (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).IsHermitian := by
    intro e _
    refine r4_isHermitian_real_smul e.1 ?_
    refine (r4s1_isHermitian_partialTraceAnc (r4s1_channelRef_isHermitian _ ?_)).sub
      htarg_dens.1.isHermitian
    have hsync_d := r4_syncBankBelow_isDensityOperator e.2.2 (m + 1) hm hσ
    exact (r4s2_unitConj_isDensityOperator
      (r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)) _) hsync_d).1.isHermitian
  have hHerm_sum : (D.map fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
      (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
        (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).sum.IsHermitian :=
    r4s1_isHermitian_list_sum _ fun X hX => by
      rcases List.mem_map.mp hX with ⟨e, he, rfl⟩
      exact hHerm_elem e he
  rw [WildeQIT.traceDist, hsub]
  have hadd := r4s1_traceNorm_add_le (r4_isHermitian_real_smul p_abort hHerm_err) hHerm_sum
  rw [r4s1_traceNorm_smul_of_nonneg hp_nn hHerm_err] at hadd
  have hsum_le := r4s1_traceNorm_list_sum_le _ (fun X hX => by
    rcases List.mem_map.mp hX with ⟨e, he, rfl⟩
    exact hHerm_elem e he)
  have herr_le : WildeQIT.traceNorm (r4_partialTraceAnc σ_err - target_mat) ≤ 2 :=
    r4s1_traceDist_density_le_two (r4s1_isDensityOperator_partialTraceAnc hσ_err) htarg_dens
  have hlist_le :
      ((D.map fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
        (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
          (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).map
        WildeQIT.traceNorm).sum ≤
      (D.map fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum := by
    rw [List.map_map]
    clear hadd hsum_le hsub hpt_out htarg_split hHerm_sum hHerm_err herr_le
    have hterm : ∀ e ∈ D,
        WildeQIT.traceNorm ((e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)) ≤
        e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R := by
      intro e he
      have he_nn := r4_rotOutcome_nonneg d m c bank e he
      have he_prop := r4_rotOutcome_props d m hm c bank e he
      have hHerm_e : (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat).IsHermitian := by
        refine (r4s1_isHermitian_partialTraceAnc (r4s1_channelRef_isHermitian _ ?_)).sub
          htarg_dens.1.isHermitian
        have hsync_d := r4_syncBankBelow_isDensityOperator e.2.2 (m + 1) hm hσ
        exact (r4s2_unitConj_isDensityOperator
          (r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)) _) hsync_d).1.isHermitian
      rw [r4s1_traceNorm_smul_of_nonneg he_nn hHerm_e]
      exact mul_le_mul_of_nonneg_left (hcont e.2.1 he_prop.1 e.2.2 he_prop.2) he_nn
    have hlist_aux : ∀ (L : List (ℝ × ℕ × r4_Bank d)),
        (∀ e ∈ L, WildeQIT.traceNorm ((e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)) ≤
          e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R) →
        (L.map (WildeQIT.traceNorm ∘ fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
          (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
            (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat))).sum ≤
        (L.map fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          exact add_le_add (hL x List.mem_cons_self)
            (ih fun e he => hL e (List.mem_cons_of_mem x he))
    exact hlist_aux D hterm
  have hcomb : p_abort * WildeQIT.traceNorm (r4_partialTraceAnc σ_err - target_mat) +
      ((D.map fun e => (e.1 : ℂ) • (r4_partialTraceAnc ((cont e.2.1 e.2.2).channelRef m_ref
        (r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) target)
          (r4_syncBankBelow n d a_raw a_P m_ref e.2.2 (m + 1) hm σ))) - target_mat)).map
        WildeQIT.traceNorm).sum ≤
      2 * p_abort + (D.map fun e => e.1 * r4_binomErr ((e.2.1 - r4_emptyCount e.2.2) / 2) R).sum := by
    have hp2 : p_abort * WildeQIT.traceNorm (r4_partialTraceAnc σ_err - target_mat) ≤ 2 * p_abort := by
      nlinarith [mul_le_mul_of_nonneg_left herr_le hp_nn]
    exact add_le_add hp2 hlist_le
  linarith only [hadd, hsum_le, hcomb, r4_errBound_le_binomErr d m hm c bank R]

open Classical in
private lemma r4_truncGate_classify {n : ℕ} (D : ℕ) (hD : 4 ≤ D) (g : GateApp (r4_truncDyadicGates D) n)
    (hnot : ¬ (g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = Gate.ofMatrix2 cnot)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
  rcases g.mem with hCT | ⟨j, hj1, hjD, hj_eq⟩
  · rcases hCT with h | h | h
    · exact False.elim (hnot (Or.inl h))
    · refine ⟨2, by norm_num, by omega, ?_⟩
      rw [h]
      dsimp only [Gate.ofMatrix1]
      congr 1
      ext x y
      simp [r4s2_rot_pi_div_four_eq_gateT]
    · exact False.elim (hnot (Or.inr h))
  · exact ⟨j, hj1, hjD, hj_eq⟩

open Classical in
private noncomputable def r4_compileA
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (n D a_raw : ℕ) (hD : 4 ≤ D) :
    AdaptiveCircuit (r4_truncDyadicGates D) n →
    ℕ → r4_Bank (D + 1) → AdaptiveCircuit CliffordTS (r4_N n (D + 1) a_raw a_P)
  | .done, _, _ => .done
  | .measure q next, f, bank =>
      .measure (r4_dataWire n (D + 1) a_raw a_P q) (fun out =>
        r4_compileA a_P P n D a_raw hD (next out) f bank)
  | .gate g next, f, bank =>
      if hg : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = Gate.ofMatrix2 cnot then
        have hg_mem : g.gate ∈ CliffordTS := by
          rcases hg with hg | hg <;> rw [hg]
          · exact r4s2_hadamard_mem_cliffordTS
          · exact r4s2_cnot_mem_cliffordTS
        .gate ⟨g.gate, hg_mem, g.wires.trans (r4_dataWireEmb n (D + 1) a_raw a_P)⟩
          (r4_compileA a_P P n D a_raw hD next f bank)
      else
        have hdy := r4_truncGate_classify D hD g hg
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        let har : g.gate.arity = 1 := congrArg Gate.arity hj.2.2
        let q : Fin n := g.wires (Fin.cast har.symm 0)
        let dw := r4_dataWire n (D + 1) a_raw a_P q
        if hj1 : j = 1 then
          .gate (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS dw)
            (r4_compileA a_P P n D a_raw hD next f bank)
        else
          let m := j - 2
          have hm : m + 2 < D + 1 := by omega
          r4_compileRot a_P P n (D + 1) a_raw m hm dw
            (r4_ValidTarget_dataWire n (D + 1) a_raw a_P (m + 2) q)
            f bank (fun f' bank' =>
              r4_compileA a_P P n D a_raw hD next f' bank')

open Classical in
private theorem r4_compileA_maxCountIn
    (a_P : ℕ) (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (n D a_raw : ℕ) (hD : 4 ≤ D) :
    ∀ (A : AdaptiveCircuit (r4_truncDyadicGates D) n) (f : ℕ) (bank : r4_Bank (D + 1)),
      (r4_compileA a_P P n D a_raw hD A f bank).maxCountIn {tGate} ≤
        2 * (f + r4_emptyCount bank)
  | .done, _, _ => by simp [r4_compileA, AdaptiveCircuit.maxCountIn]
  | .measure q next, f, bank => by
      simp only [r4_compileA, AdaptiveCircuit.maxCountIn]
      exact max_le (r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD (next false) f bank)
        (r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD (next true) f bank)
  | .gate g next, f, bank => by
      dsimp only [r4_compileA]
      by_cases hg : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = Gate.ofMatrix2 cnot
      · rw [dif_pos hg]
        simp only [AdaptiveCircuit.maxCountIn]
        have hne : g.gate ∉ ({tGate} : Set Gate) := by
          rcases hg with hg | hg <;> rw [hg]
          · exact r4s2_hadamard_ne_tGate
          · exact r4s2_cnot_ne_tGate
        rw [if_neg hne, zero_add]
        exact r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD next f bank
      · rw [dif_neg hg]
        have hdy := r4_truncGate_classify D hD g hg
        let j := Classical.choose hdy
        by_cases hj1 : j = 1
        · rw [dif_pos hj1]
          simp only [AdaptiveCircuit.maxCountIn]
          rw [if_neg (by dsimp [app1]; simpa [sGate] using r4s2_sGate_ne_tGate), zero_add]
          exact r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD next f bank
        · rw [dif_neg hj1]
          refine le_trans (r4_compileRot_maxCountIn a_P P hP_budget n (D + 1) a_raw _ _ _ _ f bank
            (fun f' bank' => r4_compileA a_P P n D a_raw hD next f' bank') 0
            (fun f' b' => by
              rw [zero_add]
              exact r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD next f' b')) (by omega)

open Classical in
private theorem r4_compileA_maxGates
    (a_P : ℕ) (P : HalvingQuery (4 + a_P)) (hP_budget : P.budget 1 4)
    (n D a_raw : ℕ) (hD : 4 ≤ D) :
    let K_step : ℕ := max 5 (r4_hqMaxSteps P + 4 * a_P + 1)
    ∀ (A : AdaptiveCircuit (r4_truncDyadicGates D) n) (f : ℕ) (bank : r4_Bank (D + 1)),
      (r4_compileA a_P P n D a_raw hD A f bank).maxGates ≤
        A.maxGates + K_step * f
  | .done, _, _ => by simp [r4_compileA, AdaptiveCircuit.maxGates]
  | .measure q next, f, bank => by
      simp only [r4_compileA, AdaptiveCircuit.maxGates]
      have ihf := r4_compileA_maxGates a_P P hP_budget n D a_raw hD (next false) f bank
      have iht := r4_compileA_maxGates a_P P hP_budget n D a_raw hD (next true) f bank
      exact max_le (by omega) (by omega)
  | .gate g next, f, bank => by
      dsimp only [r4_compileA]
      by_cases hg : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = Gate.ofMatrix2 cnot
      · rw [dif_pos hg]
        simp only [AdaptiveCircuit.maxGates]
        have ih := r4_compileA_maxGates a_P P hP_budget n D a_raw hD next f bank
        omega
      · rw [dif_neg hg]
        have hdy := r4_truncGate_classify D hD g hg
        let j := Classical.choose hdy
        by_cases hj1 : j = 1
        · rw [dif_pos hj1]
          simp only [AdaptiveCircuit.maxGates]
          have ih := r4_compileA_maxGates a_P P hP_budget n D a_raw hD next f bank
          omega
        · rw [dif_neg hj1]
          refine le_trans (r4_compileRot_maxGates a_P P hP_budget n (D + 1) a_raw _ _ _ _ f bank
            (fun f' bank' => r4_compileA a_P P n D a_raw hD next f' bank') next.maxGates
            (fun f' b' => r4_compileA_maxGates a_P P hP_budget n D a_raw hD next f' b')) ?_
          simp only [AdaptiveCircuit.maxGates]
          omega

open Classical in
private theorem r4_compileA_close
    (a_P : ℕ) (P : HalvingQuery (4 + a_P))
    (hP_budget : P.budget 1 4)
    (hP_eq : ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
      AdaptiveCircuit.dataChannelRef (n := 4) (a := a_P) (P.run θ) m (zeroLast ρ) =
        (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ))
    (n D a_raw : ℕ) (hD : 4 ≤ D) :
    ∀ (A : AdaptiveCircuit (r4_truncDyadicGates D) n)
      (f : ℕ) (bank : r4_Bank (D + 1)) (m_ref : ℕ)
      (σ : Matrix (Fin m_ref × Qubits (r4_N n (D + 1) a_raw a_P))
        (Fin m_ref × Qubits (r4_N n (D + 1) a_raw a_P)) ℂ),
      WildeQIT.IsDensityOperator σ →
      r4_HasAncStateLe n (D + 1) a_raw a_P D bank σ →
      WildeQIT.traceDist
        (r4_partialTraceAnc
          ((r4_compileA a_P P n D a_raw hD A f bank).channelRef m_ref σ))
        (A.channelRef m_ref (r4_partialTraceAnc σ)) ≤
        r4_binomErr ((f - r4_emptyCount bank) / 2) A.maxGates
  | .done, f, bank, m_ref, σ, _, _ => by
      have hdone :
          r4_partialTraceAnc
            ((r4_compileA a_P P n D a_raw hD .done f bank).channelRef m_ref σ) =
          (.done : AdaptiveCircuit (r4_truncDyadicGates D) n).channelRef m_ref (r4_partialTraceAnc σ) := by
        simp [r4_compileA, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
      rw [hdone, r4s1_traceDist_self]
      exact r4_binomErr_nonneg _ _
  | .gate g next, f, bank, m_ref, σ, hσ, hanc => by
      dsimp only [r4_compileA]
      by_cases hg : g.gate = Gate.ofMatrix1 hadamard ∨ g.gate = Gate.ofMatrix2 cnot
      · rw [dif_pos hg, r4s2_channelRef_gate, r4s2_channelRef_gate]
        have hg_mem : g.gate ∈ CliffordTS := by
          rcases hg with hg | hg <;> rw [hg]
          · exact r4s2_hadamard_mem_cliffordTS
          · exact r4s2_cnot_mem_cliffordTS
        let g' : GateApp CliffordTS (r4_N n (D + 1) a_raw a_P) :=
          ⟨g.gate, hg_mem, g.wires.trans (r4_dataWireEmb n (D + 1) a_raw a_P)⟩
        let σ' := r4_unitConj (embedOp g'.gate.mat g'.wires) σ
        have hU : embedOp g'.gate.mat g'.wires ∈
            Matrix.unitaryGroup (Qubits (r4_N n (D + 1) a_raw a_P)) ℂ :=
          r4s1_embedOp_isUnitary (r4s1_cliffordTS_isUnitary g.gate hg_mem) g'.wires
        have hσ'_dens : WildeQIT.IsDensityOperator σ' := r4s2_unitConj_isDensityOperator hU hσ
        have hanc' : r4_HasAncStateLe n (D + 1) a_raw a_P D bank σ' :=
          r4_HasAncStateLe_unitConj_data g.gate.mat g.wires hanc
        have hpt' :
            r4_partialTraceAnc σ' =
            r4_unitConj (embedOp g.gate.mat g.wires) (r4_partialTraceAnc σ) :=
          r4_partialTraceAnc_unitConj_embedOp_data g.gate.mat g.wires σ
        have ih := r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD next f bank m_ref σ' hσ'_dens hanc'
        rw [hpt'] at ih
        refine le_trans ih (r4_binomErr_mono_right _ ?_)
        simp only [AdaptiveCircuit.maxGates]
        exact Nat.le_add_left next.maxGates 1
      · rw [dif_neg hg]
        have hdy := r4_truncGate_classify D hD g hg
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        let har : g.gate.arity = 1 := congrArg Gate.arity hj.2.2
        let q : Fin n := g.wires (Fin.cast har.symm 0)
        let dw := r4_dataWire n (D + 1) a_raw a_P q
        have hg_op : embedOp g.gate.mat g.wires = r4_rotOnWire (r4_θ j) q := by
          rw [r4s1_embedOp_of_gate_eq hj.2.2 g.wires (r4_w1 q) (fun i => by rw [Fin.eq_zero i]; rfl)]
          rfl
        by_cases hj1 : j = 1
        · rw [dif_pos hj1, r4s2_channelRef_gate, r4s2_channelRef_gate]
          have hS_small : embedOp g.gate.mat g.wires =
              embedOp (Gate.ofMatrix1 (rot (Real.pi / 2))).mat (r4_w1 q) := by
            rw [hg_op, hj1]
            dsimp only [r4_rotOnWire, r4_θ, r4_w1, Gate.ofMatrix1]
            congr 1; simp [pow_one]
          have hweq : (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS dw).wires =
              (r4_w1 q).trans (r4_dataWireEmb n (D + 1) a_raw a_P) := by ext i; rfl
          let σ' := r4_unitConj (embedOp (Gate.ofMatrix1 (rot (Real.pi / 2))).mat
              ((r4_w1 q).trans (r4_dataWireEmb n (D + 1) a_raw a_P))) σ
          have hσ'_dens : WildeQIT.IsDensityOperator σ' :=
            r4s2_unitConj_isDensityOperator
              (r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)) _) hσ
          have hanc' : r4_HasAncStateLe n (D + 1) a_raw a_P D bank σ' :=
            r4_HasAncStateLe_unitConj_data (Gate.ofMatrix1 (rot (Real.pi / 2))).mat (r4_w1 q) hanc
          have hpt' : r4_partialTraceAnc σ' =
              r4_unitConj (embedOp g.gate.mat g.wires) (r4_partialTraceAnc σ) :=
            (r4_partialTraceAnc_unitConj_embedOp_data
              (Gate.ofMatrix1 (rot (Real.pi / 2))).mat (r4_w1 q) σ).trans (by rw [hS_small])
          have hgate_eq :
              r4_unitConj (embedOp (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS dw).gate.mat
                (app1 (rot (Real.pi / 2)) r4s2_sGate_mem_cliffordTS dw).wires) σ = σ' := by
            dsimp only [σ']
            rw [← hweq]
            rfl
          rw [hgate_eq]
          change WildeQIT.traceDist
            (r4_partialTraceAnc ((r4_compileA a_P P n D a_raw hD next f bank).channelRef m_ref σ'))
            (next.channelRef m_ref (r4_unitConj (embedOp g.gate.mat g.wires) (r4_partialTraceAnc σ))) ≤ _
          rw [← hpt']
          refine le_trans (r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD
            next f bank m_ref σ' hσ'_dens hanc') (r4_binomErr_mono_right _ ?_)
          simp only [AdaptiveCircuit.maxGates]
          exact Nat.le_add_left next.maxGates 1
        · rw [dif_neg hj1]
          let m := j - 2
          have hm : m + 2 < D + 1 := by omega
          have hm_eq : m + 2 = j := by omega
          let target_mat := (AdaptiveCircuit.gate g next).channelRef m_ref (r4_partialTraceAnc σ)
          have htarg_dens : WildeQIT.IsDensityOperator target_mat :=
            r4s1_isDensityOperator_channelRef (r4_truncDyadicGates_isUnitary D) _
              (r4s1_isDensityOperator_partialTraceAnc hσ)
          have hanc_m : r4_HasAncStateLe n (D + 1) a_raw a_P (m + 2) bank σ :=
            r4_HasAncStateLe_mono (by omega) hanc
          simp only [AdaptiveCircuit.maxGates]
          rw [add_comm 1 next.maxGates]
          refine r4_compileRot_close a_P P hP_budget hP_eq n (D + 1) a_raw m hm dw
            (r4_ValidTarget_dataWire n (D + 1) a_raw a_P (m + 2) q) f bank
            (fun f' bank' => r4_compileA a_P P n D a_raw hD next f' bank')
            m_ref σ target_mat next.maxGates hσ hanc_m htarg_dens ?_
          intro f' _ bank' hagree
          let σ_end := r4_unitConj (r4_rotOnWire (r4_θ (m + 2)) dw)
            (r4_syncBankBelow n (D + 1) a_raw a_P m_ref bank' (m + 1) hm σ)
          have hσ_end_dens : WildeQIT.IsDensityOperator σ_end :=
            r4s2_unitConj_isDensityOperator
              (r4s1_embedOp_isUnitary (r4s1_ofMatrix1_isUnitary (r4s1_rot_mem_unitary _)) _)
              (r4_syncBankBelow_isDensityOperator bank' (m + 1) hm hσ)
          have hrot_eq : r4_rotOnWire (r4_θ (m + 2)) dw =
              embedOp (Gate.ofMatrix1 (rot (r4_θ (m + 2)))).mat
                ((r4_w1 q).trans (r4_dataWireEmb n (D + 1) a_raw a_P)) := by
            dsimp [r4_rotOnWire]; congr 1
          have hrot_q : r4_rotOnWire (r4_θ (m + 2)) q =
              embedOp (Gate.ofMatrix1 (rot (r4_θ (m + 2)))).mat (r4_w1 q) := by
            dsimp [r4_rotOnWire]; congr 1
          have hanc_end : r4_HasAncStateLe n (D + 1) a_raw a_P D bank' σ_end := by
            have hanc_sync := r4_syncBankBelow_preserves_HasAncStateLe bank bank' (m + 1) hm
              (fun v hv => hagree v (by omega)) (by simpa using hanc)
            have hdata := r4_HasAncStateLe_unitConj_data
              (Gate.ofMatrix1 (rot (r4_θ (m + 2)))).mat (r4_w1 q) hanc_sync
            dsimp only [σ_end]
            rw [hrot_eq]
            exact hdata
          have hpt_end : r4_partialTraceAnc σ_end =
              r4_unitConj (embedOp g.gate.mat g.wires) (r4_partialTraceAnc σ) := by
            dsimp only [σ_end]
            rw [hrot_eq]
            exact (r4_partialTraceAnc_unitConj_embedOp_data
              (Gate.ofMatrix1 (rot (r4_θ (m + 2)))).mat (r4_w1 q) _).trans
              (by rw [← hrot_q, r4_syncBankBelow_partialTraceAnc bank' (m + 1) hm σ, hm_eq, hg_op])
          have hch_eq : target_mat = next.channelRef m_ref (r4_partialTraceAnc σ_end) := by
            dsimp only [target_mat]
            rw [r4s2_channelRef_gate, hpt_end]
          rw [hch_eq]
          exact r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD next f' bank'
            m_ref σ_end hσ_end_dens hanc_end
  | .measure q next, f, bank, m_ref, σ, hσ, hanc => by
      dsimp only [r4_compileA]
      rw [r4s2_channelRef_measure, r4s2_channelRef_measure]
      rcases r4s1_proj_decomp_density (r4_dataWire n (D + 1) a_raw a_P q) hσ with
        ⟨pf, pt, σf, σt, hpf0, hpt0, hpft, hσf, hσt, hdecf, hdect⟩
      change r4_unitConj (AdaptiveCircuit.proj (r4_dataWire n (D + 1) a_raw a_P q) false) σ =
        (pf : ℂ) • σf at hdecf
      change r4_unitConj (AdaptiveCircuit.proj (r4_dataWire n (D + 1) a_raw a_P q) true) σ =
        (pt : ℂ) • σt at hdect
      rw [hdecf, hdect, r4s2_channelRef_smul, r4s2_channelRef_smul,
        r4s1_partialTraceAnc_add, r4s1_partialTraceAnc_smul, r4s1_partialTraceAnc_smul]
      have hptf :
          r4_unitConj (AdaptiveCircuit.proj q false) (r4_partialTraceAnc σ) =
          (pf : ℂ) • r4_partialTraceAnc σf := by
        rw [← r4_partialTraceAnc_unitConj_proj_data q false σ]
        change r4_partialTraceAnc
          (r4_unitConj (AdaptiveCircuit.proj (r4_dataWire n (D + 1) a_raw a_P q) false) σ) = _
        rw [hdecf, r4s1_partialTraceAnc_smul]
      have hptt :
          r4_unitConj (AdaptiveCircuit.proj q true) (r4_partialTraceAnc σ) =
          (pt : ℂ) • r4_partialTraceAnc σt := by
        rw [← r4_partialTraceAnc_unitConj_proj_data q true σ]
        change r4_partialTraceAnc
          (r4_unitConj (AdaptiveCircuit.proj (r4_dataWire n (D + 1) a_raw a_P q) true) σ) = _
        rw [hdect, r4s1_partialTraceAnc_smul]
      rw [hptf, hptt, r4s2_channelRef_smul, r4s2_channelRef_smul]
      let cf := r4_compileA a_P P n D a_raw hD (next false) f bank
      let ct := r4_compileA a_P P n D a_raw hD (next true) f bank
      have hsub :
          (((pf : ℂ) • r4_partialTraceAnc (cf.channelRef m_ref σf) +
            (pt : ℂ) • r4_partialTraceAnc (ct.channelRef m_ref σt)) -
           ((pf : ℂ) • (next false).channelRef m_ref (r4_partialTraceAnc σf) +
            (pt : ℂ) • (next true).channelRef m_ref (r4_partialTraceAnc σt))) =
          (pf : ℂ) • (r4_partialTraceAnc (cf.channelRef m_ref σf) -
            (next false).channelRef m_ref (r4_partialTraceAnc σf)) +
          (pt : ℂ) • (r4_partialTraceAnc (ct.channelRef m_ref σt) -
            (next true).channelRef m_ref (r4_partialTraceAnc σt)) := by
        simp only [smul_sub]; abel
      have hHermf :
          (r4_partialTraceAnc (cf.channelRef m_ref σf) -
            (next false).channelRef m_ref (r4_partialTraceAnc σf)).IsHermitian :=
        (r4s1_isHermitian_partialTraceAnc (r4s1_channelRef_isHermitian _ hσf.1.isHermitian)).sub
          (r4s1_channelRef_isHermitian _ (r4s1_isDensityOperator_partialTraceAnc hσf).1.isHermitian)
      have hHermt :
          (r4_partialTraceAnc (ct.channelRef m_ref σt) -
            (next true).channelRef m_ref (r4_partialTraceAnc σt)).IsHermitian :=
        (r4s1_isHermitian_partialTraceAnc (r4s1_channelRef_isHermitian _ hσt.1.isHermitian)).sub
          (r4s1_channelRef_isHermitian _ (r4s1_isDensityOperator_partialTraceAnc hσt).1.isHermitian)
      have htermf :
          pf * WildeQIT.traceNorm
            (r4_partialTraceAnc (cf.channelRef m_ref σf) -
              (next false).channelRef m_ref (r4_partialTraceAnc σf)) ≤
          pf * r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates := by
        by_cases hpf_zero : pf = 0
        · rw [hpf_zero]; simp
        · have hancf := r4_HasAncStateLe_of_proj_data_smul q false hpf_zero hanc hdecf
          have ihf := r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD (next false) f bank m_ref σf hσf hancf
          have hmono := r4_binomErr_mono_right ((f - r4_emptyCount bank) / 2)
            (le_max_left (next false).maxGates (next true).maxGates)
          exact mul_le_mul_of_nonneg_left (le_trans ihf hmono) hpf0
      have htermt :
          pt * WildeQIT.traceNorm
            (r4_partialTraceAnc (ct.channelRef m_ref σt) -
              (next true).channelRef m_ref (r4_partialTraceAnc σt)) ≤
          pt * r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates := by
        by_cases hpt_zero : pt = 0
        · rw [hpt_zero]; simp
        · have hanct := r4_HasAncStateLe_of_proj_data_smul q true hpt_zero hanc hdect
          have iht := r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD (next true) f bank m_ref σt hσt hanct
          have hmono := r4_binomErr_mono_right ((f - r4_emptyCount bank) / 2)
            (le_max_right (next false).maxGates (next true).maxGates)
          exact mul_le_mul_of_nonneg_left (le_trans iht hmono) hpt0
      rw [WildeQIT.traceDist, hsub]
      have hadd := r4s1_traceNorm_add_le
        (r4_isHermitian_real_smul pf hHermf) (r4_isHermitian_real_smul pt hHermt)
      rw [r4s1_traceNorm_smul_of_nonneg hpf0 hHermf, r4s1_traceNorm_smul_of_nonneg hpt0 hHermt] at hadd
      calc WildeQIT.traceNorm
            ((pf : ℂ) • (r4_partialTraceAnc (cf.channelRef m_ref σf) -
                (next false).channelRef m_ref (r4_partialTraceAnc σf)) +
              (pt : ℂ) • (r4_partialTraceAnc (ct.channelRef m_ref σt) -
                (next true).channelRef m_ref (r4_partialTraceAnc σt)))
          ≤ pf * WildeQIT.traceNorm
              (r4_partialTraceAnc (cf.channelRef m_ref σf) -
                (next false).channelRef m_ref (r4_partialTraceAnc σf)) +
            pt * WildeQIT.traceNorm
              (r4_partialTraceAnc (ct.channelRef m_ref σt) -
                (next true).channelRef m_ref (r4_partialTraceAnc σt)) := hadd
        _ ≤ pf * r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates +
            pt * r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates :=
            add_le_add htermf htermt
        _ = (pf + pt) * r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates := by ring
        _ = r4_binomErr ((f - r4_emptyCount bank) / 2) (AdaptiveCircuit.measure q next).maxGates := by rw [hpft, one_mul]

end Remark4Step5Compile

section Remark4Step6HoeffdingAndAsymp

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

private def r4_transZeroGates {S : Set Gate} {n : ℕ} :
    (A : AdaptiveCircuit S n) → A.maxGates ≤ 0 → AdaptiveCircuit CliffordTS (n + 0)
  | .done, _ => .done
  | .gate _ _, h => False.elim (by simp [AdaptiveCircuit.maxGates] at h)
  | .measure q next, h =>
      .measure q (fun out =>
        r4_transZeroGates (next out) (by
          simp only [AdaptiveCircuit.maxGates] at h
          cases out
          · exact le_trans (le_max_left _ _) h
          · exact le_trans (le_max_right _ _) h))

private theorem r4_transZeroGates_maxGates {S : Set Gate} {n : ℕ}
    (A : AdaptiveCircuit S n) (h : A.maxGates ≤ 0) :
    (r4_transZeroGates A h).maxGates = 0 := by
  induction A with
  | done => rfl
  | gate _ _ => simp [AdaptiveCircuit.maxGates] at h
  | measure q next ih =>
      simp only [r4_transZeroGates, AdaptiveCircuit.maxGates, ih false, ih true, max_self]

private theorem r4_transZeroGates_maxCountIn {S : Set Gate} {n : ℕ} (P : Set Gate)
    (A : AdaptiveCircuit S n) (h : A.maxGates ≤ 0) :
    (r4_transZeroGates A h).maxCountIn P = 0 := by
  induction A with
  | done => rfl
  | gate _ _ => simp [AdaptiveCircuit.maxGates] at h
  | measure q next ih =>
      simp only [r4_transZeroGates, AdaptiveCircuit.maxCountIn, ih false, ih true, max_self]

private theorem r4_transZeroGates_krausList {S : Set Gate} {n : ℕ}
    (A : AdaptiveCircuit S n) (h : A.maxGates ≤ 0) :
    (r4_transZeroGates A h).krausList = A.krausList := by
  induction A with
  | done => rfl
  | gate _ _ => simp [AdaptiveCircuit.maxGates] at h
  | measure q next ih =>
      simp only [r4_transZeroGates, AdaptiveCircuit.krausList, ih false, ih true]
      rfl

private theorem r4_dataChannelRef_zero_anc {S₁ S₂ : Set Gate} {n : ℕ}
    (A' : AdaptiveCircuit S₁ (n + 0)) (A : AdaptiveCircuit S₂ n)
    (hkraus : A'.krausList = A.krausList) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    A'.dataChannelRef m_ref ρ = A.channelRef m_ref ρ := by
  dsimp only [AdaptiveCircuit.dataChannelRef, AdaptiveCircuit.channelRef]
  rw [Finset.sum_eq_single (fun _ : Fin 0 => false)
    (fun j _ hj => False.elim (hj (funext fun i => Fin.elim0 i)))
    (fun h => False.elim (h (Finset.mem_univ _)))]
  have hcomp : ∀ K : Matrix (Qubits (n + 0)) (Qubits (n + 0)) ℂ,
      AdaptiveCircuit.ancillaCompress K (fun _ => false) = K := by
    intro K; ext x y
    simp only [AdaptiveCircuit.ancillaCompress, Matrix.of_apply]
    have hx : Fin.append x (fun _ : Fin 0 => false) = x := by
      funext i; have hi : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := rfl
      rw [hi, Fin.append_left]; rfl
    have hy : Fin.append y (fun _ : Fin 0 => false) = y := by
      funext i; have hi : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := rfl
      rw [hi, Fin.append_left]; rfl
    rw [hx, hy]
  simp_rw [hcomp, hkraus]
  rfl

private lemma r4_cosh_le_exp_half_sq (u : ℝ) (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hf_diff : Differentiable ℝ f := fun x =>
    (differentiableAt_id.mul Real.differentiableAt_cosh).sub Real.differentiableAt_sinh
  have hf_deriv : ∀ x : ℝ, deriv f x = x * Real.sinh x := by
    intro x
    have hd : HasDerivAt f (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    simpa [one_mul, add_sub_cancel_left] using hd.deriv
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn
    intro x hx
    rw [hf_deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
    exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
    intro x hx
    have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simpa [f] using h0
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hh_diff : Differentiable ℝ h := fun x =>
    (((differentiableAt_id.pow 2).div_const 2).neg.exp).mul Real.differentiableAt_cosh
  have hh_deriv : ∀ x : ℝ, deriv h x = -Real.exp (-(x ^ 2 / 2)) * f x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-(2 * x ^ 1 / 2))) x := by
      have hp : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-(2 * x ^ 1 / 2)) x := by
        simpa [Pi.neg_def] using ((hasDerivAt_pow 2 x).div_const 2).neg
      exact hp.exp
    have hd := hexp.mul (Real.hasDerivAt_cosh x)
    have hval : Real.exp (-(x ^ 2 / 2)) * (-(2 * x ^ 1 / 2)) * Real.cosh x +
        Real.exp (-(x ^ 2 / 2)) * Real.sinh x = -Real.exp (-(x ^ 2 / 2)) * f x := by
      dsimp only [f]
      simp only [pow_one]
      ring
    rw [← hval]
    exact hd.deriv
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hh_diff.continuous.continuousOn
      hh_diff.differentiableOn
    intro x hx
    rw [hh_deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
    have h1 := hf_nonneg x hx0
    have h2 : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
    nlinarith
  have hh_le : h u ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) hu hu
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hh_le
  dsimp only [h] at hh_le
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc Real.cosh u = Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hh_le hpos.le
    _ = Real.exp (u ^ 2 / 2) := mul_one _

private lemma r4_hoeffding_binom_tail (G m : ℕ) (hm_pos : 0 < m) (h2G : 2 * G ≤ m) :
    (∑ k ∈ Finset.range G, (m.choose k : ℝ)) / (2 : ℝ) ^ m ≤
      Real.exp (-((m : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m : ℝ))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hdiff_nonneg : 0 ≤ (m : ℝ) - 2 * (G : ℝ) := by
    have : 2 * (G : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2G
    linarith
  let u : ℝ := ((m : ℝ) - 2 * (G : ℝ)) / (m : ℝ)
  have hu : 0 ≤ u := div_nonneg hdiff_nonneg hm_real.le
  have hG_le_m : G ≤ m := by omega
  have hterm_le : ∀ k ∈ Finset.range G,
      (m.choose k : ℝ) * Real.exp (u * ((m : ℝ) - 2 * (G : ℝ))) ≤
        (m.choose k : ℝ) * (Real.exp (-u)) ^ k * (Real.exp u) ^ (m - k) := by
    intro k hk
    have hkG : k < G := Finset.mem_range.mp hk
    have hk_le_m : k ≤ m := le_trans hkG.le hG_le_m
    have hpow : (Real.exp (-u)) ^ k * (Real.exp u) ^ (m - k) =
        Real.exp (u * ((m : ℝ) - 2 * (k : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_m
      rw [hmk]
      ring
    rw [mul_assoc, hpow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine Real.exp_le_exp.mpr ?_
    refine mul_le_mul_of_nonneg_left ?_ hu
    have hkG' : (k : ℝ) ≤ (G : ℝ) := by exact_mod_cast hkG.le
    linarith
  have hsum_le :
      (∑ k ∈ Finset.range G, (m.choose k : ℝ)) * Real.exp (u * ((m : ℝ) - 2 * (G : ℝ))) ≤
        (2 : ℝ) ^ m * Real.exp ((m : ℝ) * u ^ 2 / 2) := by
    calc (∑ k ∈ Finset.range G, (m.choose k : ℝ)) * Real.exp (u * ((m : ℝ) - 2 * (G : ℝ)))
        = ∑ k ∈ Finset.range G, (m.choose k : ℝ) * Real.exp (u * ((m : ℝ) - 2 * (G : ℝ))) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range G, (m.choose k : ℝ) * (Real.exp (-u)) ^ k * (Real.exp u) ^ (m - k) :=
            Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (Real.exp (-u)) ^ k * (Real.exp u) ^ (m - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_trans hG_le_m (Nat.le_succ m)))
              (fun k _ _ => by positivity)
      _ = (Real.exp (-u) + Real.exp u) ^ m := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (2 * Real.cosh u) ^ m := by
            rw [Real.cosh_eq]
            congr 1; ring
      _ ≤ (2 * Real.exp (u ^ 2 / 2)) ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            exact mul_le_mul_of_nonneg_left (r4_cosh_le_exp_half_sq u hu) (by norm_num)
      _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * u ^ 2 / 2) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 1; ring_nf
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ h2m_pos]
  calc (∑ k ∈ Finset.range G, (m.choose k : ℝ))
      = ((∑ k ∈ Finset.range G, (m.choose k : ℝ)) * Real.exp (u * ((m : ℝ) - 2 * (G : ℝ)))) *
          Real.exp (-(u * ((m : ℝ) - 2 * (G : ℝ)))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ((2 : ℝ) ^ m * Real.exp ((m : ℝ) * u ^ 2 / 2)) *
          Real.exp (-(u * ((m : ℝ) - 2 * (G : ℝ)))) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * u ^ 2 / 2 + -(u * ((m : ℝ) - 2 * (G : ℝ)))) := by
          rw [mul_assoc, ← Real.exp_add]
    _ = Real.exp (-((m : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m : ℝ))) * (2 : ℝ) ^ m := by
          rw [mul_comm ((2 : ℝ) ^ m)]
          congr 2
          dsimp only [u]
          field_simp [hm_real.ne']
          ring

private lemma r4_hoeffding_exponent_ge {G m : ℕ} (hG : 1 ≤ G) {L : ℝ} (hL : 0 ≤ L)
    (hm : 2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L) + 4 * L ≤ (m : ℝ)) :
    L ≤ ((m : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m : ℝ)) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  let Δ : ℝ := (m : ℝ) - 2 * (G : ℝ)
  have hΔ_ge : 4 * Real.sqrt ((G : ℝ) * L) + 4 * L ≤ Δ := by dsimp [Δ]; linarith
  have hΔ_nonneg : 0 ≤ Δ := by
    have : 0 ≤ 4 * Real.sqrt ((G : ℝ) * L) + 4 * L := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  change L ≤ Δ ^ 2 / (2 * (m : ℝ))
  rw [le_div_iff₀ (by positivity)]
  by_cases hcase : 2 * (G : ℝ) ≤ Δ
  · have hm_le : (m : ℝ) ≤ 2 * Δ := by dsimp [Δ] at *; linarith
    have hL4 : 4 * L ≤ Δ := by
      have : 0 ≤ 4 * Real.sqrt ((G : ℝ) * L) := by positivity
      linarith
    calc L * (2 * (m : ℝ)) ≤ L * (2 * (2 * Δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
      _ = (4 * L) * Δ := by ring
      _ ≤ Δ * Δ := mul_le_mul_of_nonneg_right hL4 hΔ_nonneg
      _ = Δ ^ 2 := by ring
  · have hm_lt : (m : ℝ) < 4 * (G : ℝ) := by dsimp [Δ] at *; linarith
    have hsq : 16 * ((G : ℝ) * L) ≤ Δ ^ 2 := by
      have h1 : 4 * Real.sqrt ((G : ℝ) * L) ≤ Δ := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have hGL : 0 ≤ (G : ℝ) * L := by positivity
      rw [mul_pow, Real.sq_sqrt hGL] at h2
      linarith
    calc L * (2 * (m : ℝ)) ≤ L * (2 * (4 * (G : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
      _ = 8 * ((G : ℝ) * L) := by ring
      _ ≤ 16 * ((G : ℝ) * L) := by
          have : 0 ≤ (G : ℝ) * L := by positivity
          linarith
      _ ≤ Δ ^ 2 := hsq

private lemma r4_g_isLittleO (C₃' : ℝ) (ε : ℕ → ℝ) (hε_pos : ∀ G, 0 < ε G)
    (hε : (fun G : ℕ => Real.log (1 / min (ε G) 1)) =o[Filter.atTop] (fun G : ℕ => (G : ℝ))) :
    let ε' : ℕ → ℝ := fun G => min (ε G) 1
    let L : ℕ → ℝ := fun G => max (Real.log (8 / ε' G)) 1
    (fun G : ℕ =>
      56 * C₃' * Real.log (2 * max (G : ℝ) 1 / ε' G) +
        16 * Real.sqrt ((G : ℝ) * L G) + 16 * L G + 8)
      =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
  intro ε' L
  have hid_tendsto : Filter.Tendsto (fun G : ℕ => (G : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hconst_o : ∀ a : ℝ, (fun _ : ℕ => a) =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := fun a =>
    (Asymptotics.isLittleO_const_id_atTop a).comp_tendsto hid_tendsto
  have hlogG_o : (fun G : ℕ => Real.log (G : ℝ)) =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
    have hlog_id : Real.log =o[Filter.atTop] (fun x : ℝ => x) := by
      simpa [Real.rpow_one] using isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
    exact hlog_id.comp_tendsto hid_tendsto
  have hterm1 : (fun G : ℕ => Real.log (2 * max (G : ℝ) 1 / ε' G))
      =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
    have hbase : (fun G : ℕ => Real.log 2 + Real.log (G : ℝ) + Real.log (1 / ε' G))
        =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) :=
      ((hconst_o (Real.log 2)).add hlogG_o).add hε
    refine hbase.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with G hG
    have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
    have hmax : max (G : ℝ) 1 = (G : ℝ) := max_eq_left (by exact_mod_cast hG)
    have hε'_pos : 0 < ε' G := lt_min (hε_pos G) zero_lt_one
    rw [hmax, show 2 * (G : ℝ) / ε' G = (2 * (G : ℝ)) * (1 / ε' G) by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hG_pos.ne']
  have hL_o : L =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
    have hlog8 : (fun G : ℕ => Real.log (8 / ε' G)) =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
      have h1 : (fun G : ℕ => Real.log 8 + Real.log (1 / ε' G))
          =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) :=
        (hconst_o (Real.log 8)).add hε
      refine h1.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards with G
      have hε'_pos : 0 < ε' G := lt_min (hε_pos G) zero_lt_one
      rw [show 8 / ε' G = 8 * (1 / ε' G) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h1_o := hconst_o 1
    rw [Asymptotics.isLittleO_iff] at hlog8 h1_o ⊢
    intro c hc
    filter_upwards [hlog8 (half_pos hc), h1_o (half_pos hc),
      Filter.eventually_ge_atTop 1] with G hG1 hG2 _
    have hL_nonneg : 0 ≤ L G := le_trans (by norm_num) (le_max_right _ _)
    have hG_nn : 0 ≤ (G : ℝ) := Nat.cast_nonneg G
    rw [Real.norm_of_nonneg hL_nonneg, Real.norm_of_nonneg hG_nn]
    dsimp only [L]
    rcases le_total (Real.log (8 / ε' G)) 1 with hle | hle
    · rw [max_eq_right hle]
      have h2' : 1 ≤ c / 2 * (G : ℝ) := by
        simpa [Real.norm_of_nonneg hG_nn] using hG2
      nlinarith
    · rw [max_eq_left hle]
      have h1_nn : 0 ≤ Real.log (8 / ε' G) := by linarith
      have h1' : Real.log (8 / ε' G) ≤ c / 2 * (G : ℝ) := by
        simpa [Real.norm_of_nonneg h1_nn, Real.norm_of_nonneg hG_nn] using hG1
      nlinarith
  have hsqrt_o : (fun G : ℕ => Real.sqrt ((G : ℝ) * L G))
      =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) := by
    rw [Asymptotics.isLittleO_iff] at hL_o ⊢
    intro c hc
    filter_upwards [hL_o (sq_pos_of_pos hc), Filter.eventually_ge_atTop 1] with G hGL _
    have hG_nn : 0 ≤ (G : ℝ) := Nat.cast_nonneg G
    have hL_nn : 0 ≤ L G := le_trans (by norm_num) (le_max_right _ _)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hG_nn]
    rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hG_nn] at hGL
    calc Real.sqrt ((G : ℝ) * L G)
        ≤ Real.sqrt ((G : ℝ) * (c ^ 2 * (G : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hGL hG_nn)
      _ = Real.sqrt ((c * (G : ℝ)) ^ 2) := by congr 1; ring
      _ = c * (G : ℝ) := Real.sqrt_sq (mul_nonneg hc.le hG_nn)
  exact (((hterm1.const_mul_left (56 * C₃')).add (hsqrt_o.const_mul_left 16)).add
    (hL_o.const_mul_left 16)).add (hconst_o 8)

private lemma r4_log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma r4_real_pow_ge_of_ceil_div_log2 (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil_ge : Real.log x / Real.log 2 ≤ (Nat.ceil (Real.log x / Real.log 2) : ℝ) :=
    Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (Real.log x / Real.log 2) ≤
      (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_ge
  have h_eq : (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
    rw [← Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by linarith)]
    rfl
  rw [h_eq, Real.rpow_natCast] at hrpow
  exact hrpow

private lemma r4_log2Gε_le (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 < ε) :
    Real.log (2 * (G : ℝ) / ε) ≤ 2 * (G : ℝ) + Real.log (1 / ε) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hsplit_log : Real.log (2 * (G : ℝ) / ε) =
      Real.log 2 + Real.log (G : ℝ) + Real.log (1 / ε) := by
    rw [show 2 * (G : ℝ) / ε = 2 * (G : ℝ) * (1 / ε) by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith)]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogG_le : Real.log (G : ℝ) ≤ (G : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (G : ℝ))]
  linarith

private lemma r4_d_le_log (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) + 4 + 1 : ℕ) : ℝ) ≤
      28 * Real.log (2 * (G : ℝ) / ε) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have h2Gε_ge2 : (2 : ℝ) ≤ 2 * (G : ℝ) / ε :=
    (le_div_iff₀ hε0).mpr (by nlinarith)
  have hlog2Gε_ge : (1 / 2 : ℝ) < Real.log (2 * (G : ℝ) / ε) := by
    have h1 : Real.log 2 ≤ Real.log (2 * (G : ℝ) / ε) :=
      Real.log_le_log (by norm_num) h2Gε_ge2
    linarith [r4_log_two_gt_half]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h64pi_ge : (64 : ℝ) ≤ 64 * Real.pi * (G : ℝ) / ε := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact (le_div_iff₀ hε0).mpr (by nlinarith)
  have hceil_lt : (Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) : ℝ) ≤
      Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2 + 1 := by
    refine (Nat.ceil_lt_add_one ?_).le
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hlog64 : Real.log (64 * Real.pi * (G : ℝ) / ε) ≤
      7 * Real.log 2 + Real.log (2 * (G : ℝ) / ε) := by
    have h1 : 64 * Real.pi * (G : ℝ) / ε ≤ 128 * (2 * (G : ℝ) / ε) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hGε : 0 ≤ (G : ℝ) / ε := by positivity
      have hlhs : 64 * Real.pi * (G : ℝ) / ε = (64 * Real.pi) * ((G : ℝ) / ε) := by ring
      have hrhs : 128 * (2 * (G : ℝ) / ε) = 256 * ((G : ℝ) / ε) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (by linarith) hGε
    have h2 : Real.log (64 * Real.pi * (G : ℝ) / ε) ≤ Real.log (128 * (2 * (G : ℝ) / ε)) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (128 * (2 * (G : ℝ) / ε)) =
        Real.log ((2 : ℝ) ^ 7) + Real.log (2 * (G : ℝ) / ε) := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num]
      exact Real.log_mul (by positivity) (by linarith)
    rw [h3, Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hdiv_le : Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2 ≤
      7 + 2 * Real.log (2 * (G : ℝ) / ε) := by
    rw [div_le_iff₀ hlog2_pos]
    have hmul : (7 + 2 * Real.log (2 * (G : ℝ) / ε)) * Real.log 2 =
        7 * Real.log 2 + Real.log (2 * (G : ℝ) / ε) * (2 * Real.log 2) := by ring
    rw [hmul]
    have h2log2 : 1 ≤ 2 * Real.log 2 := by linarith [r4_log_two_gt_half]
    have hnonneg : 0 ≤ Real.log (2 * (G : ℝ) / ε) := by linarith
    nlinarith
  have hd_cast : ((Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) + 4 + 1 : ℕ) : ℝ) =
      (Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) : ℝ) + 5 := by
    push_cast; ring
  linarith

end Remark4Step6HoeffdingAndAsymp

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℕ → ℝ, (∀ G, 0 < ε G) →
      (fun G : ℕ => Real.log (1 / min (ε G) 1)) =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) →
      ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun G : ℕ => (G : ℝ)) ∧
        ∀ (n G : ℕ) (A : AdaptiveCircuit dyadicGates n), A.maxGates ≤ G →
          ∃ (a : ℕ) (A' : AdaptiveCircuit CliffordTS (n + a)),
            (A'.maxGates : ℝ) ≤ C * ((G : ℝ) + Real.log (1 / min (ε G) 1)) ∧
            (A'.maxCountIn {tGate} : ℝ) ≤ 8 * (G : ℝ) + g G ∧
            DiamondClose A'.dataChannelRef A.channelRef (ε G) := by
  obtain ⟨C₃, h3⟩ := ConstOverheadCompile.Main.Supplement.theorem_3
  obtain ⟨a_P, P, hP_budget, hP_eq⟩ := ConstOverheadCompile.Main.Supplement.phase_halving_four_T
  let C₃' : ℝ := max C₃ 1
  have hC₃'_ge1 : 1 ≤ C₃' := le_max_right C₃ 1
  let K_step : ℕ := max 5 (r4_hqMaxSteps P + 4 * a_P + 1)
  let C : ℝ := 112 * C₃' + 1 + 48 * (K_step : ℝ)
  have hC_pos : 0 < C := by
    have : 0 < (112 * C₃' : ℝ) := by linarith only [hC₃'_ge1]
    positivity
  refine ⟨C, hC_pos, fun ε hε_pos hε_o => ?_⟩
  let ε' : ℕ → ℝ := fun G => min (ε G) 1
  let L : ℕ → ℝ := fun G => max (Real.log (8 / ε' G)) 1
  let g : ℕ → ℝ := fun G =>
    56 * C₃' * Real.log (2 * max (G : ℝ) 1 / ε' G) +
      16 * Real.sqrt ((G : ℝ) * L G) + 16 * L G + 8
  refine ⟨g, r4_g_isLittleO C₃' ε hε_pos hε_o, fun n G A hAG => ?_⟩
  have hε'_pos : 0 < ε' G := lt_min (hε_pos G) zero_lt_one
  have hε'_le1 : ε' G ≤ 1 := min_le_right (ε G) 1
  have hlog_1ε'_nn : 0 ≤ Real.log (1 / ε' G) := Real.log_nonneg ((one_le_div hε'_pos).mpr hε'_le1)
  rcases Nat.eq_zero_or_pos G with rfl | hG_pos
  · have hA0 : A.maxGates ≤ 0 := hAG
    refine ⟨0, r4_transZeroGates A hA0, ?_, ?_, ?_⟩
    · rw [r4_transZeroGates_maxGates]
      simp only [Nat.cast_zero]
      exact mul_nonneg hC_pos.le (by linarith)
    · rw [r4_transZeroGates_maxCountIn]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      have h2_ge2 : (2 : ℝ) ≤ 2 * max ((0 : ℕ) : ℝ) 1 / ε' 0 := by
        simp only [Nat.cast_zero, max_eq_right zero_le_one, mul_one]
        exact (le_div_iff₀ hε'_pos).mpr (by linarith)
      have hlog_ge0 : 0 ≤ Real.log (2 * max ((0 : ℕ) : ℝ) 1 / ε' 0) :=
        Real.log_nonneg (by linarith)
      have hL_ge0 : 0 ≤ L 0 := le_trans (by norm_num) (le_max_right _ _)
      dsimp only [g]
      have hC3'_nn : 0 ≤ C₃' := by linarith
      positivity
    · intro m ρ _
      rw [r4_dataChannelRef_zero_anc _ A (r4_transZeroGates_krausList A hA0) m ρ]
      simp only [WildeQIT.traceDist, sub_self, WildeQIT.traceNorm, Matrix.conjTranspose_zero,
        Matrix.mul_zero, CFC.sqrt_zero, Matrix.trace_zero, Complex.zero_re]
      exact (hε_pos 0).le
  · have hG_ge1 : 1 ≤ G := hG_pos
    have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_ge1
    have h64pi_ge : (64 : ℝ) ≤ 64 * Real.pi * (G : ℝ) / ε' G := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have h1 : 64 * ε' G ≤ 64 * Real.pi * (G : ℝ) := by nlinarith only [hpi, hG_real, hε'_le1]
      exact (le_div_iff₀ hε'_pos).mpr h1
    let D : ℕ := Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε' G) / Real.log 2) + 4
    have hD_ge4 : 4 ≤ D := by omega
    let d : ℕ := D + 1
    have hd_ge1 : 1 ≤ d := by omega
    have h2D_ge : 64 * Real.pi * (G : ℝ) / ε' G ≤ (2 : ℝ) ^ D := by
      have h1 := r4_real_pow_ge_of_ceil_div_log2
        (64 * Real.pi * (G : ℝ) / ε' G) (by linarith only [h64pi_ge])
      have hpow : (2 : ℝ) ^ Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε' G) / Real.log 2) ≤
          (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans h1 hpow
    have hD_pi_bound : Real.pi / (2 : ℝ) ^ D ≤ ε' G / (4 * (G : ℝ)) := by
      have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
      have h1 : 64 * Real.pi * (G : ℝ) ≤ (2 : ℝ) ^ D * ε' G := (div_le_iff₀ hε'_pos).mp h2D_ge
      rw [div_le_div_iff₀ h2D_pos (by positivity)]
      have hprod : 0 ≤ Real.pi * (G : ℝ) := by positivity
      linarith only [h1, hprod]
    have hD_prep_bound : 4 * ((1 : ℝ) / 2) ^ d ≤ ε' G / 4 := by
      have h1 : 4 * ((1 : ℝ) / 2) ^ d = 2 / (2 : ℝ) ^ D := by
        dsimp only [d]; rw [pow_succ, div_pow, one_pow]; field_simp; ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2D_ge_8 : 8 / ε' G ≤ (2 : ℝ) ^ D := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hnum : 8 ≤ 64 * Real.pi * (G : ℝ) := by nlinarith only [hpi, hG_real]
        exact le_trans (div_le_div_of_nonneg_right hnum hε'_pos.le) h2D_ge
      have h2 : 8 ≤ (2 : ℝ) ^ D * ε' G := (div_le_iff₀ hε'_pos).mp h2D_ge_8
      linarith only [h2]
    have hd_le_log : (d : ℝ) ≤ 28 * Real.log (2 * (G : ℝ) / ε' G) :=
      r4_d_le_log G hG_ge1 (ε' G) hε'_pos hε'_le1
    -- Step A: Truncate A
    let A_trunc := r4_truncA D A
    have hA_trunc_max : A_trunc.maxGates ≤ G := le_trans (r4_truncA_maxGates D A) hAG
    have hA_trunc_close : ∀ m_ref ρ, WildeQIT.IsDensityOperator ρ →
        WildeQIT.traceDist (A_trunc.channelRef m_ref ρ) (A.channelRef m_ref ρ) ≤ ε' G / 4 := by
      intro m_ref ρ hρ
      have h1 := r4_truncA_close D (by positivity) hD_pi_bound A m_ref ρ hρ
      have h2 : (A.maxGates : ℝ) * (ε' G / (4 * (G : ℝ))) ≤ (G : ℝ) * (ε' G / (4 * (G : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hAG) (by positivity)
      have h3' : (G : ℝ) * (ε' G / (4 * (G : ℝ))) = ε' G / 4 := by field_simp
      linarith only [h1, h2, h3']
    -- Step B: theorem_3 prep
    obtain ⟨a_raw, U_raw, φ, hU_size_raw, hU_err⟩ := h3 d hd_ge1
    have hU_size : (U_raw.size : ℝ) ≤ C₃' * (d : ℝ) :=
      le_trans hU_size_raw (mul_le_mul_of_nonneg_right (le_max_left C₃ 1) (Nat.cast_nonneg d))
    let a := (d + a_raw) + ((d + a_raw) + d * (1 + a_P))
    let cPrep : Circuit CliffordTS a := r4_cPrep (a_P := a_P) U_raw
    obtain ⟨hPrep_norm, hPrep_close⟩ :=
      r4_cPrep_mulVec_and_close (a_P := a_P) U_raw φ hU_err
    -- Step C: Compile A_trunc
    let m_cut : ℕ := Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) + 1
    let bank₀ : r4_Bank d := fun _ => true
    let B_circ := r4_compileA a_P P n D a_raw hD_ge4 A_trunc (2 * m_cut) bank₀
    let A' := r4_prependCircuit (r4_liftAncCircuit n cPrep) B_circ
    refine ⟨a, A', ?_, ?_, ?_⟩
    · -- Gate count bound
      have hmax : (A'.maxGates : ℝ) = (cPrep.size : ℝ) + (B_circ.maxGates : ℝ) := by
        dsimp only [A']
        rw [r4_prependCircuit_maxGates, r4_liftAncCircuit_size]
        push_cast; ring
      have hcPrep_sz : (cPrep.size : ℝ) ≤ 2 * C₃' * (d : ℝ) := by
        have h1 : cPrep.size = 2 * U_raw.size := r4_cPrep_size (a_P := a_P) U_raw
        have h2 : (cPrep.size : ℝ) = 2 * (U_raw.size : ℝ) := by exact_mod_cast h1
        rw [h2]; linarith only [hU_size]
      have hB_circ_max : (B_circ.maxGates : ℝ) ≤ (G : ℝ) + 2 * (K_step : ℝ) * (m_cut : ℝ) := by
        have h1 := r4_compileA_maxGates a_P P hP_budget n D a_raw hD_ge4 A_trunc (2 * m_cut) bank₀
        have hnat : B_circ.maxGates ≤ G + 2 * K_step * m_cut := by
          dsimp only [B_circ, K_step] at h1 ⊢
          nlinarith
        exact_mod_cast hnat
      have hL_le : L G ≤ 3 + Real.log (1 / ε' G) := by
        have hlog8 : Real.log (8 / ε' G) ≤ 3 + Real.log (1 / ε' G) := by
          rw [show 8 / ε' G = 8 * (1 / ε' G) by ring, Real.log_mul (by norm_num) (by positivity)]
          have hlog8_le : Real.log ((2 : ℝ) ^ 3) ≤ 3 := by
            rw [Real.log_pow]; push_cast
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h8eq : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [← h8eq] at hlog8_le
          linarith
        exact max_le hlog8 (by linarith only [hlog_1ε'_nn])
      have hL_nn : 0 ≤ L G := le_trans (by norm_num) (le_max_right _ _)
      have ham_gm : 4 * Real.sqrt ((G : ℝ) * L G) ≤ 2 * (G : ℝ) + 2 * L G := by
        have hsq : (4 * Real.sqrt ((G : ℝ) * L G)) ^ 2 ≤ (2 * (G : ℝ) + 2 * L G) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hdiff : 0 ≤ 4 * ((G : ℝ) - L G) ^ 2 := by positivity
          linarith
        nlinarith [Real.sqrt_nonneg ((G : ℝ) * L G)]
      have hm_cut_ub : (m_cut : ℝ) ≤ 24 * ((G : ℝ) + Real.log (1 / ε' G)) := by
        have hceil : (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) ≤
            2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hm_eq : (m_cut : ℝ) =
            (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) + 1 := by
          dsimp only [m_cut]; push_cast; ring
        linarith only [hm_eq, hceil, ham_gm, hL_le, hG_real, hlog_1ε'_nn]
      have hlog2Gε_le : Real.log (2 * (G : ℝ) / ε' G) ≤ 2 * (G : ℝ) + Real.log (1 / ε' G) :=
        r4_log2Gε_le G hG_ge1 (ε' G) hε'_pos
      have hd_sum : (d : ℝ) ≤ 56 * ((G : ℝ) + Real.log (1 / ε' G)) := by
        linarith only [hd_le_log, hlog2Gε_le, hlog_1ε'_nn]
      have hcPrep_bound : (cPrep.size : ℝ) ≤ 112 * C₃' * ((G : ℝ) + Real.log (1 / ε' G)) := by
        have h1 : 2 * C₃' * (d : ℝ) ≤ 2 * C₃' * (56 * ((G : ℝ) + Real.log (1 / ε' G))) :=
          mul_le_mul_of_nonneg_left hd_sum (by linarith only [hC₃'_ge1])
        linarith only [hcPrep_sz, h1]
      have hB_bound : (B_circ.maxGates : ℝ) ≤ (1 + 48 * (K_step : ℝ)) * ((G : ℝ) + Real.log (1 / ε' G)) := by
        have hK_nn : (0 : ℝ) ≤ (K_step : ℝ) := Nat.cast_nonneg _
        have h1 : 2 * (K_step : ℝ) * (m_cut : ℝ) ≤
            2 * (K_step : ℝ) * (24 * ((G : ℝ) + Real.log (1 / ε' G))) :=
          mul_le_mul_of_nonneg_left hm_cut_ub (by linarith)
        linarith only [hB_circ_max, h1, hlog_1ε'_nn]
      rw [hmax]
      dsimp only [C]
      linarith only [hcPrep_bound, hB_bound]
    · -- T-count bound
      have htc_prep : (A'.maxCountIn {tGate} : ℝ) ≤ (cPrep.size : ℝ) + (B_circ.maxCountIn {tGate} : ℝ) := by
        have h1 : A'.maxCountIn {tGate} ≤ cPrep.size + B_circ.maxCountIn {tGate} := by
          dsimp only [A']
          simpa [r4_liftAncCircuit_size] using
            r4_prependCircuit_maxCountIn_le {tGate} (r4_liftAncCircuit n cPrep) B_circ
        exact_mod_cast h1
      have hcPrep_sz : (cPrep.size : ℝ) ≤ 2 * C₃' * (d : ℝ) := by
        have h1 : cPrep.size = 2 * U_raw.size := r4_cPrep_size (a_P := a_P) U_raw
        have h2 : (cPrep.size : ℝ) = 2 * (U_raw.size : ℝ) := by exact_mod_cast h1
        rw [h2]; linarith only [hU_size]
      have hcPrep_log : (cPrep.size : ℝ) ≤ 56 * C₃' * Real.log (2 * max (G : ℝ) 1 / ε' G) := by
        have hmax : max (G : ℝ) 1 = (G : ℝ) := max_eq_left hG_real
        rw [hmax]
        have h1 : 2 * C₃' * (d : ℝ) ≤ 2 * C₃' * (28 * Real.log (2 * (G : ℝ) / ε' G)) :=
          mul_le_mul_of_nonneg_left hd_le_log (by linarith only [hC₃'_ge1])
        linarith only [hcPrep_sz, h1]
      have hB_tc : (B_circ.maxCountIn {tGate} : ℝ) ≤ 4 * (m_cut : ℝ) := by
        have hemp : r4_emptyCount bank₀ = 0 := by simp [r4_emptyCount, bank₀]
        have h1 := r4_compileA_maxCountIn a_P P hP_budget n D a_raw hD_ge4 A_trunc (2 * m_cut) bank₀
        rw [hemp, add_zero] at h1
        have hnat : B_circ.maxCountIn {tGate} ≤ 4 * m_cut := by
          dsimp only [B_circ] at h1 ⊢; omega
        exact_mod_cast hnat
      have hL_nn : 0 ≤ L G := le_trans (by norm_num) (le_max_right _ _)
      have hceil : (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) ≤
          2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hm_eq : (m_cut : ℝ) =
          (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) + 1 := by
        dsimp only [m_cut]; push_cast; ring
      have hm_ub : 4 * (m_cut : ℝ) ≤
          8 * (G : ℝ) + 16 * Real.sqrt ((G : ℝ) * L G) + 16 * L G + 8 := by
        linarith only [hm_eq, hceil]
      dsimp only [g]
      linarith only [htc_prep, hcPrep_log, hB_tc, hm_ub]
    · -- Diamond distance bound
      intro m_ref ρ hρ
      dsimp only [A']
      rw [r4s1_prependAnc_dataChannelRef]
      have hgrad_norm := r4_norm_sq_gradBankVec d a_raw a_P
      have h1 : WildeQIT.traceDist
          (r4_partialTraceAnc (B_circ.channelRef m_ref
            (r4_tensorAncVec (cPrep.unitary.mulVec (r4_ket0Anc a)) ρ)))
          (r4_partialTraceAnc (B_circ.channelRef m_ref
            (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ))) ≤ ε' G / 4 := by
        have hcast : (((-2 * φ : ℝ) : ℂ)) = (-2 * φ : ℂ) := by push_cast; rfl
        have hPrep_close' : Real.sqrt (∑ z : Qubits a,
            ‖Complex.exp (((-2 * φ : ℝ) : ℂ) * Complex.I) *
              (cPrep.unitary.mulVec (r4_ket0Anc a)) z -
              r4_gradBankVec d a_raw a_P z‖ ^ 2) ≤
            2 * ((1 : ℝ) / 2) ^ d := by
          simpa only [hcast] using hPrep_close
        have happrox := r4s1_channelWithAnc_approx_le
          r4s1_cliffordTS_isUnitary B_circ hPrep_norm hgrad_norm
          (by positivity) (-2 * φ) hPrep_close' m_ref hρ
        linarith only [happrox, hD_prep_bound]
      have hσ_dens : WildeQIT.IsDensityOperator
          (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) :=
        r4s1_isDensityOperator_tensorAncVec hgrad_norm hρ
      have hanc₀ : r4_HasAncStateLe n (D + 1) a_raw a_P D bank₀
          (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) :=
        r4_HasAncStateLe_init n d a_raw a_P ρ
      have h2_raw := r4_compileA_close a_P P hP_budget hP_eq n D a_raw hD_ge4
        A_trunc (2 * m_cut) bank₀ m_ref
        (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ) hσ_dens hanc₀
      rw [r4_partialTraceAnc_tensorAncVec hgrad_norm ρ] at h2_raw
      have hemp0 : r4_emptyCount bank₀ = 0 := by simp [r4_emptyCount, bank₀]
      have hdiv0 : (2 * m_cut - r4_emptyCount bank₀) / 2 = m_cut := by
        rw [hemp0, Nat.sub_zero, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv0] at h2_raw
      have h2 : WildeQIT.traceDist
          (r4_partialTraceAnc (B_circ.channelRef m_ref
            (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ)))
          (A_trunc.channelRef m_ref ρ) ≤ ε' G / 4 := by
        have hmono := r4_binomErr_mono_right m_cut hA_trunc_max
        have hL_nn : 0 ≤ L G := le_trans (by norm_num) (le_max_right _ _)
        have hm_ge_real : 2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G ≤ (m_cut : ℝ) := by
          have hceil : 2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G ≤
              (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) := Nat.le_ceil _
          have hm_eq : (m_cut : ℝ) =
              (Nat.ceil (2 * (G : ℝ) + 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G) : ℝ) + 1 := by
            dsimp only [m_cut]; push_cast; ring
          linarith only [hceil, hm_eq]
        have hm_pos : 0 < m_cut := by dsimp only [m_cut]; omega
        have h2G : 2 * G ≤ m_cut := by
          have : (2 * G : ℝ) ≤ (m_cut : ℝ) := by
            have : 0 ≤ 4 * Real.sqrt ((G : ℝ) * L G) + 4 * L G := by positivity
            linarith only [hm_ge_real, this]
          exact_mod_cast this
        have htail := r4_hoeffding_binom_tail G m_cut hm_pos h2G
        have hexp_ge := r4_hoeffding_exponent_ge hG_ge1 hL_nn hm_ge_real
        have hneg_le : -(((m_cut : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m_cut : ℝ))) ≤ -L G :=
          neg_le_neg hexp_ge
        have hL_ge_log : Real.log (8 / ε' G) ≤ L G := le_max_left _ _
        have hexp_le : Real.exp (-((m_cut : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m_cut : ℝ))) ≤
            ε' G / 8 := by
          rw [neg_div]
          calc Real.exp (-(((m_cut : ℝ) - 2 * (G : ℝ)) ^ 2 / (2 * (m_cut : ℝ))))
              ≤ Real.exp (-L G) := Real.exp_le_exp.mpr hneg_le
            _ ≤ Real.exp (-Real.log (8 / ε' G)) := Real.exp_le_exp.mpr (neg_le_neg hL_ge_log)
            _ = ε' G / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        dsimp only [r4_binomErr] at h2_raw hmono
        linarith only [h2_raw, hmono, htail, hexp_le]
      have h3' := hA_trunc_close m_ref ρ hρ
      have hHerm1 : (r4_partialTraceAnc (B_circ.channelRef m_ref
          (r4_tensorAncVec (cPrep.unitary.mulVec (r4_ket0Anc a)) ρ))).IsHermitian :=
        r4s1_isHermitian_partialTraceAnc
          (r4s1_channelRef_isHermitian B_circ
            (r4s1_isDensityOperator_tensorAncVec hPrep_norm hρ).1.isHermitian)
      have hHerm2 : (r4_partialTraceAnc (B_circ.channelRef m_ref
          (r4_tensorAncVec (r4_gradBankVec d a_raw a_P) ρ))).IsHermitian :=
        r4s1_isHermitian_partialTraceAnc (r4s1_channelRef_isHermitian B_circ hσ_dens.1.isHermitian)
      have hHerm3 : (A_trunc.channelRef m_ref ρ).IsHermitian :=
        r4s1_channelRef_isHermitian A_trunc hρ.1.isHermitian
      have hHerm4 : (A.channelRef m_ref ρ).IsHermitian :=
        r4s1_channelRef_isHermitian A hρ.1.isHermitian
      have htri1 := r4s1_traceDist_triangle hHerm1 hHerm2 hHerm3
      have htri2 := r4s1_traceDist_triangle hHerm1 hHerm3 hHerm4
      have hmin_le : ε' G ≤ ε G := min_le_left (ε G) 1
      linarith only [h1, h2, h3', htri1, htri2, hmin_le, hε'_pos]

