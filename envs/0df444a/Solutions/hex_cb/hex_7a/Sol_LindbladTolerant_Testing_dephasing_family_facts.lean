-- Prove2me | solution 1 for LindbladTolerant.Testing.dephasing_family_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:29:22.706171+00:00
-- url     : https://prove2.me/submissions/ba1dc4a9-6ae7-49f1-b2c5-fec8c9b7800a

import Definitions.hex_ca.hex_ce.Def_LindbladTolerant_Testing_lower_bound_model
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix ENNReal MatrixOrder

namespace LindbladTolerant.Testing.DephFacts
open LindbladTolerant.Testing

section TN
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tn_eq (M : Matrix ι ι ℂ) : QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  have h : (0 : Matrix ι ι ℂ) ≤ Mᴴ * M := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  rw [CFC.sqrt_eq_real_sqrt _ h, cfcₙ_eq_cfc]

theorem W_le (M U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖(M * U).trace‖ ≤ WildeQIT.traceNorm M :=
  (WildeQIT.DiamondDist.property_9_1_6 M).2 ⟨U, hU, rfl⟩

theorem W_att (M : Matrix ι ι ℂ) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm M = ‖(M * U).trace‖ :=
  (WildeQIT.DiamondDist.property_9_1_6 M).1

theorem W_nonneg (M : Matrix ι ι ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  obtain ⟨U, _, hU⟩ := W_att M
  rw [hU]; exact norm_nonneg _

theorem W_add (A B : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  obtain ⟨U, hU, h⟩ := W_att (A + B)
  rw [h, Matrix.add_mul, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (W_le A U hU) (W_le B U hU))

theorem W_smul_le (c : ℂ) (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (c • A) ≤ ‖c‖ * WildeQIT.traceNorm A := by
  obtain ⟨U, hU, h⟩ := W_att (c • A)
  rw [h, Matrix.smul_mul, Matrix.trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (W_le A U hU) (norm_nonneg _)

theorem W_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (c • A) = ‖c‖ * WildeQIT.traceNorm A := by
  by_cases hc : c = 0
  · subst hc
    have := W_nonneg ((0:ℂ) • A)
    have h2 := W_smul_le (0:ℂ) A
    simp only [norm_zero, zero_mul] at h2 ⊢
    linarith
  · apply le_antisymm (W_smul_le c A)
    have h1 := W_smul_le c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [inv_mul_eq_div, le_div_iff₀ hn] at h1
    linarith

theorem W_conj (V A : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    WildeQIT.traceNorm (V * A * V) ≤ WildeQIT.traceNorm A := by
  obtain ⟨U, hU, h⟩ := W_att (V * A * V)
  rw [h]
  have : (V * A * V * U).trace = (A * (V * U * V)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [this]
  exact W_le A _ (mul_mem (mul_mem hV hU) hV)

theorem perm_unitary (σ : Equiv.Perm ι) : σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem W_single (a b : ι) : 1 ≤ WildeQIT.traceNorm (Matrix.single a b (1 : ℂ)) := by
  have := W_le (Matrix.single a b (1 : ℂ)) _ (perm_unitary (Equiv.swap a b))
  refine le_trans (le_of_eq ?_) this
  rw [Matrix.trace_single_mul]
  simp [Equiv.swap_apply_right]

end TN

section Deph
variable {n : ℕ}

def sR (hn : 0 < n) (x : Qubits n) : ℝ := if x ⟨0, hn⟩ then -1 else 1
def sgn (hn : 0 < n) (x : Qubits n) : ℂ := ((sR hn x : ℝ) : ℂ)

theorem sR_sq (hn : 0 < n) (x : Qubits n) : sR hn x * sR hn x = 1 := by
  unfold sR; split_ifs <;> norm_num

theorem star_sgn (hn : 0 < n) (x : Qubits n) : star (sgn hn x) = sgn hn x := by
  simp [sgn, Complex.conj_ofReal]

theorem Z_apply (hn : 0 < n) (x y : Qubits n) :
    dephasingPauli n x y = if x = y then sgn hn x else 0 := by
  by_cases h : x = y
  · subst h; simp only [dephasingPauli, if_true, dif_pos hn, sgn, sR]; split_ifs <;> simp
  · simp [dephasingPauli, h]

theorem deph_apply (hn : 0 < n) (γ : ℝ) (i j r s : Qubits n) :
    dephasing n γ (i, j) (r, s) =
      if i = r ∧ j = s then (γ : ℂ) * (sgn hn i * sgn hn j - 1) else 0 := by
  simp only [dephasing, conjugation, Matrix.smul_apply, Matrix.sub_apply, Z_apply hn,
    Matrix.one_apply, smul_eq_mul]
  by_cases h1 : i = r <;> by_cases h2 : j = s
  · subst h1; subst h2; simp [star_sgn]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem tensor_apply (hn : 0 < n) (γ : ℝ) (x : Op (Qubits n × Qubits n))
    (i j : Qubits n × Qubits n) :
    tensorId (dephasing n γ) x i j = (γ : ℂ) * (sgn hn i.1 * sgn hn j.1 - 1) * x i j := by
  unfold tensorId
  rw [Finset.sum_eq_single i.1, Finset.sum_eq_single j.1]
  · rw [deph_apply hn, if_pos ⟨rfl, rfl⟩]
  · intro s _ hs; rw [deph_apply hn, if_neg (by rintro ⟨_, h⟩; exact hs h.symm), zero_mul]
  · simp
  · intro r _ hr
    apply Finset.sum_eq_zero; intro s _
    rw [deph_apply hn, if_neg (by rintro ⟨h, _⟩; exact hr h.symm), zero_mul]
  · simp

def Vd (hn : 0 < n) : Op (Qubits n × Qubits n) := Matrix.diagonal (fun p => sgn hn p.1)

theorem tensor_eq (hn : 0 < n) (γ : ℝ) (x : Op (Qubits n × Qubits n)) :
    tensorId (dephasing n γ) x = (γ : ℂ) • (Vd hn * x * Vd hn - x) := by
  ext i j
  rw [tensor_apply hn]
  simp [Vd, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem Vd_unitary (hn : 0 < n) : Vd hn ∈ Matrix.unitaryGroup (Qubits n × Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Vd, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext p
  simp only [Pi.star_apply, sgn, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, sR_sq]; simp

theorem diamond_deph (hn : 0 < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    diamond (dephasing n γ) = 2 * γ := by
  unfold diamond
  apply IsGreatest.csSup_eq
  constructor
  · let u : Qubits n := fun _ => false
    let w : Qubits n := fun _ => true
    refine ⟨Matrix.single (u, u) (w, u) 1, ?_, ?_⟩
    · intro h
      have := congrFun (congrFun h (u, u)) (w, u)
      simp at this
    · have hT : tensorId (dephasing n γ) (Matrix.single (u, u) (w, u) 1) =
          ((-2 * γ : ℝ) : ℂ) • Matrix.single (u, u) (w, u) 1 := by
        ext i j
        rw [tensor_apply hn]
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          simp [sgn, sR, u, w]; ring
        · simp
      rw [hT, tn_eq, tn_eq, W_smul]
      have h1 := W_single (u, u) (w, u)
      rw [mul_div_assoc, div_self (by linarith), mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
  · rintro y ⟨x, _, rfl⟩
    rw [tn_eq, tn_eq, tensor_eq hn]
    have hb : WildeQIT.traceNorm ((γ : ℂ) • (Vd hn * x * Vd hn - x)) ≤
        2 * γ * WildeQIT.traceNorm x := by
      rw [W_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ, sub_eq_add_neg]
      have h1 := W_add (Vd hn * x * Vd hn) (-x)
      have h2 := W_conj (Vd hn) x (Vd_unitary hn)
      have h3 : WildeQIT.traceNorm (-x) = WildeQIT.traceNorm x := by
        rw [← neg_one_smul ℂ x, W_smul]; simp
      have h4 := W_nonneg x
      nlinarith
    rcases (W_nonneg x).eq_or_lt with h | h
    · rw [← h, div_zero]; linarith
    · rw [div_le_iff₀ h]; exact hb

theorem sum_sR (hn : 0 < n) : ∑ x : Qubits n, sR hn x = 0 := by
  let f : Qubits n → Qubits n := fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)
  have hf : Function.Involutive f := by
    intro x; simp [f]
  have h2 : ∀ x, sR hn (f x) = - sR hn x := by
    intro x; simp only [f, sR, Function.update_self]; cases x ⟨0, hn⟩ <;> simp
  have h := Equiv.sum_comp (hf.toPerm f) (sR hn)
  simp only [Function.Involutive.coe_toPerm, h2, Finset.sum_neg_distrib] at h
  linarith

theorem frob_deph (hn : 0 < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    frobenius (dephasing n γ) = Real.sqrt 2 * γ := by
  have hrow : ∀ i j : Qubits n, ∑ rs : Qubits n × Qubits n,
      Complex.normSq (dephasing n γ (i, j) rs) = γ ^ 2 * (2 - 2 * sR hn i * sR hn j) := by
    intro i j
    rw [Finset.sum_eq_single (i, j)]
    · rw [deph_apply hn, if_pos ⟨rfl, rfl⟩]
      rw [show ((γ : ℂ) * (sgn hn i * sgn hn j - 1)) =
          ((γ * (sR hn i * sR hn j - 1) : ℝ) : ℂ) by simp [sgn], Complex.normSq_ofReal]
      have hi := sR_sq hn i
      have hj := sR_sq hn j
      linear_combination γ ^ 2 * (sR hn j * sR hn j) * hi + γ ^ 2 * hj
    · rintro ⟨r, s⟩ _ hne
      rw [deph_apply hn, if_neg]
      · simp
      · rintro ⟨rfl, rfl⟩; exact hne rfl
    · simp
  have hsum : ∑ i : Qubits n, ∑ j : Qubits n, γ ^ 2 * (2 - 2 * sR hn i * sR hn j) =
      2 * γ ^ 2 * (Fintype.card (Qubits n) : ℝ) ^ 2 := by
    have : ∀ i : Qubits n, ∑ j : Qubits n, γ ^ 2 * (2 - 2 * sR hn i * sR hn j) =
        2 * γ ^ 2 * (Fintype.card (Qubits n) : ℝ) := by
      intro i
      have e : ∀ j : Qubits n, γ ^ 2 * (2 - 2 * sR hn i * sR hn j) =
          2 * γ ^ 2 - (2 * γ ^ 2 * sR hn i) * sR hn j := fun j => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sR hn, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  unfold frobenius
  rw [Fintype.sum_prod_type]
  simp only [hrow]
  rw [hsum]
  have hN : (Fintype.card (Qubits n) : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, div_self (pow_ne_zero 2 hN), mul_one, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hγ]

def z0 (hn : 0 < n) : Pauli n := fun i => if i = ⟨0, hn⟩ then 3 else 0

theorem Z_eq_pauli (hn : 0 < n) : dephasingPauli n = pauliMatrix (z0 hn) := by
  ext x y
  rw [Z_apply hn]
  unfold pauliMatrix
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Finset.prod_eq_single ⟨0, hn⟩]
    · simp only [z0, if_true, onePauli, sgn, sR]
      cases x ⟨0, hn⟩ <;> simp
    · intro i _ hi; simp [z0, hi, onePauli]
    · simp
  · rw [if_neg hxy]; symm
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [z0, onePauli]
    split_ifs <;> simp_all

theorem support_z0 (hn : 0 < n) : support (z0 hn) ⊆ {⟨0, hn⟩} := by
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  rw [Finset.mem_singleton]; by_contra h'; exact hi' (if_neg h')

theorem local_jump (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    IsLocalJump k (c • dephasingPauli n) := by
  refine ⟨{⟨0, hn⟩}, by simpa using hk, ?_⟩
  intro p hp
  have hne : p ≠ z0 hn := by rintro rfl; exact hp (support_z0 hn)
  simp only [pauliCoefficient, Matrix.mul_smul, Matrix.trace_smul, Z_eq_pauli hn,
    PL.trace_pauli_mul, if_neg hne, smul_zero, zero_div]

theorem trace_Z (hn : 0 < n) : (dephasingPauli n).trace = 0 := by
  have : (dephasingPauli n).trace = ((∑ x : Qubits n, sR hn x : ℝ) : ℂ) := by
    simp [Matrix.trace, Z_apply hn, sgn]
  rw [this, sum_sR hn]; simp

def rep (hn : 0 < n) (γ : ℝ) : LindbladRepresentation n where
  hamiltonian := 0
  hermitian := Matrix.isHermitian_zero
  count := 1
  jump := fun _ => ((Real.sqrt γ : ℝ) : ℂ) • dephasingPauli n
  traceless := fun _ => by rw [Matrix.trace_smul, trace_Z hn, smul_zero]

theorem rep_count (hn : 0 < n) (γ : ℝ) : (rep hn γ).count = 1 := rfl

theorem repA (hn : 0 < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    representationA (rep hn γ) = (γ : ℂ) • 1 := by
  show (∑ a : Fin 1, ((((Real.sqrt γ : ℝ) : ℂ) • dephasingPauli n)ᴴ *
    (((Real.sqrt γ : ℝ) : ℂ) • dephasingPauli n))) = _
  rw [Fin.sum_univ_one]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Z_eq_pauli hn, (PL.pauliMatrix_isHermitian _).eq, PL.pauliMatrix_mul_self]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ]

theorem repD (hn : 0 < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    representationD (rep hn γ) = dephasing n γ := by
  have hA := repA hn γ hγ
  have hS : (∑ a, conjugation ((rep hn γ).jump a)) =
      conjugation (((Real.sqrt γ : ℝ) : ℂ) • dephasingPauli n) := by
    show (∑ a : Fin 1, conjugation (((Real.sqrt γ : ℝ) : ℂ) • dephasingPauli n)) = _
    rw [Fin.sum_univ_one]
  have hcc : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  ext ⟨i, j⟩ ⟨r, s⟩
  rw [deph_apply hn]
  simp only [representationD, hA, hS, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    conjugation, leftRight, smul_eq_mul, Matrix.one_apply, Z_apply hn]
  by_cases h1 : i = r <;> by_cases h2 : j = s
  · subst h1; subst h2
    simp [star_sgn, Complex.conj_ofReal]
    linear_combination (sgn hn i * sgn hn j) * hcc
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem gen_rep (hn : 0 < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    generator (rep hn γ) = dephasing n γ := by
  have h0 : hamiltonianGenerator (0 : Op (Qubits n)) = 0 := by
    ext ⟨i, j⟩ ⟨r, s⟩; simp [hamiltonianGenerator, leftRight]
  show hamiltonianGenerator 0 + representationD (rep hn γ) = _
  rw [h0, zero_add, repD hn γ hγ]

end Deph
end LindbladTolerant.Testing.DephFacts

open LindbladTolerant.Testing LindbladTolerant.Testing.DephFacts in
theorem solution (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (gamma : ℝ) (hgamma : 0 ≤ gamma) :
    LindbladTolerant.Testing.LocalGenerator k (LindbladTolerant.Testing.dephasing n gamma) ∧
    LindbladTolerant.Testing.diamond (LindbladTolerant.Testing.dephasing n gamma) = 2 * gamma ∧
    LindbladTolerant.Testing.canonicalD (LindbladTolerant.Testing.dephasing n gamma) =
      LindbladTolerant.Testing.dephasing n gamma ∧
    LindbladTolerant.Testing.frobenius (LindbladTolerant.Testing.dephasing n gamma) =
      Real.sqrt 2 * gamma := by
  have hn0 : 0 < n := hn
  refine ⟨⟨rep hn0 gamma, gen_rep hn0 gamma hgamma, fun _ => local_jump hn0 k hk _⟩,
    diamond_deph hn0 gamma hgamma, ?_, frob_deph hn0 gamma hgamma⟩
  have hb := (canonical_jump_block hn (rep hn0 gamma)).2.2.2.1
  rw [gen_rep hn0 gamma hgamma] at hb
  rw [← hb, repD hn0 gamma hgamma]
