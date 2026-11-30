-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_11_trotter
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:48:29.887063+00:00
-- url     : https://prove2.me/submissions/23b7f0ee-c6cf-4118-b54d-78383ad08516

import Theorems.hex_59.hex_56.Thm_TFIMPhaseDiagram_Classical_prop_8
import Theorems.hex_3c.hex_9d.Thm_TFIMPhaseDiagram_Classical_prop_9
import Theorems.hex_4e.hex_b5.Thm_TFIMPhaseDiagram_Classical_prop_10
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.Y11
open TFIMPhaseDiagram.Classical Matrix

variable {n : ℕ}

def sg (η : Fin n → ℝ) (i : Fin n) (b : Bool) : ℂ := if η i < 0 ∧ b = true then -1 else 1
def uvec (η : Fin n → ℝ) (a : Bits n) : ℂ := ∏ i, sg η i (a i)
def U (η : Fin n → ℝ) : QMat n := diagonal (uvec η)

lemma sg_sq (η : Fin n → ℝ) (i : Fin n) (b : Bool) : sg η i b * sg η i b = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma uvec_sq (η : Fin n → ℝ) (a : Bits n) : uvec η a * uvec η a = 1 := by
  unfold uvec; rw [← Finset.prod_mul_distrib]; simp [sg_sq]

lemma U_sq (η : Fin n → ℝ) : U η * U η = 1 := by
  unfold U; rw [diagonal_mul_diagonal]
  ext a b; simp only [diagonal_apply, Matrix.one_apply, uvec_sq]

lemma U_conj_apply (η : Fin n → ℝ) (A : QMat n) (a b : Bits n) :
    (U η * A * U η) a b = uvec η a * A a b * uvec η b := by
  unfold U; rw [mul_diagonal, diagonal_mul]

lemma U_mul_conj (η : Fin n → ℝ) (A B : QMat n) :
    U η * (A * B) * U η = (U η * A * U η) * (U η * B * U η) := by
  have h := U_sq η
  calc U η * (A * B) * U η = U η * A * (U η * U η) * B * U η := by rw [h]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

def psign (η : Fin n → ℝ) (P : Fin n → Pauli) : ℂ :=
  ∏ i, (if η i < 0 ∧ (P i = .X ∨ P i = .Y) then -1 else 1)

lemma site_conj (η : Fin n → ℝ) (i : Fin n) (p : Pauli) (x y : Bool) :
    sg η i x * pauliEntry p x y * sg η i y =
      (if η i < 0 ∧ (p = .X ∨ p = .Y) then -1 else 1) * pauliEntry p x y := by
  by_cases hη : η i < 0 <;> cases p <;> cases x <;> cases y <;>
    simp [sg, pauliEntry, hη, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.one_apply, Matrix.diagonal_apply]

lemma U_pauli (η : Fin n → ℝ) (P : Fin n → Pauli) :
    U η * pauliString P * U η = psign η P • pauliString P := by
  ext a b
  rw [U_conj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [uvec, pauliString, psign]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => site_conj η i (P i) (a i) (b i))

lemma psign_local_X (η : Fin n → ℝ) (i : Fin n) :
    psign η (fun j => if j = i then Pauli.X else Pauli.I) = if η i < 0 then -1 else 1 := by
  unfold psign
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma psign_local_Z (η : Fin n → ℝ) (i : Fin n) :
    psign η (fun j => if j = i then Pauli.Z else Pauli.I) = 1 := by
  unfold psign
  apply Finset.prod_eq_one; intro j _
  by_cases hj : j = i <;> simp [hj]

lemma U_X (η : Fin n → ℝ) (i : Fin n) :
    U η * localPauli .X i * U η = (if η i < 0 then (-1 : ℂ) else 1) • localPauli .X i := by
  unfold localPauli; rw [U_pauli, psign_local_X]

lemma U_Z (η : Fin n → ℝ) (i : Fin n) : U η * localPauli .Z i * U η = localPauli .Z i := by
  unfold localPauli; rw [U_pauli, psign_local_Z, one_smul]

lemma U_sum (η : Fin n → ℝ) (f : Fin n → QMat n) :
    U η * (∑ i, f i) * U η = ∑ i, U η * f i * U η := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma U_smul (η : Fin n → ℝ) (c : ℂ) (A : QMat n) : U η * (c • A) * U η = c • (U η * A * U η) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma U_add (η : Fin n → ℝ) (A B : QMat n) : U η * (A + B) * U η = U η * A * U η + U η * B * U η := by
  rw [Matrix.mul_add, Matrix.add_mul]

lemma U_hx (η : Fin n → ℝ) : U η * hx η * U η = hx (fun i => |η i|) := by
  unfold hx
  rw [U_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [U_smul, U_X, smul_smul]
  congr 1
  show (η i : ℂ) * (if η i < 0 then (-1 : ℂ) else 1) = ((|η i| : ℝ) : ℂ)
  by_cases h : η i < 0
  · rw [if_pos h, abs_of_neg h]; push_cast; ring
  · rw [if_neg h, abs_of_nonneg (not_lt.mp h)]; ring

lemma U_hz (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    U η * hz J h * U η = hz J h := by
  unfold hz
  rw [U_add, U_smul, U_sum, U_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [U_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [U_smul, U_mul_conj, U_Z, U_Z]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [U_smul, U_Z]

lemma U_ham (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    U η * hamiltonian J h η * U η = hamiltonian J h (fun i => |η i|) := by
  unfold hamiltonian; rw [U_add, U_hz, U_hx]

lemma U_inv (η : Fin n → ℝ) : (U η)⁻¹ = U η := inv_eq_left_inv (U_sq η)

lemma U_isUnit (η : Fin n → ℝ) : IsUnit (U η) := ⟨⟨U η, U η, U_sq η, U_sq η⟩, rfl⟩

lemma U_exp (η : Fin n → ℝ) (A : QMat n) : U η * matrixExp A * U η = matrixExp (U η * A * U η) := by
  unfold matrixExp
  have := Matrix.exp_conj (U η) A (U_isUnit η)
  rw [U_inv] at this
  exact this.symm

lemma U_pow (η : Fin n → ℝ) (A : QMat n) : ∀ k : ℕ, U η * (A ^ k) * U η = (U η * A * U η) ^ k
  | 0 => by simp [U_sq]
  | k + 1 => by rw [pow_succ, U_mul_conj, U_pow η A k, pow_succ]

lemma U_trotter (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) :
    U η * trotter J h η M * U η = trotter J h (fun i => |η i|) M := by
  unfold trotter
  rw [U_pow, U_mul_conj, U_exp, U_exp, U_smul, U_smul, U_hz, U_hx]

lemma trace_conj (η : Fin n → ℝ) (O A : QMat n) :
    Matrix.trace (O * A) = Matrix.trace ((U η * O * U η) * (U η * A * U η)) := by
  rw [← U_mul_conj, Matrix.mul_assoc, Matrix.trace_mul_comm (U η) _, Matrix.mul_assoc, U_sq, Matrix.mul_one]

lemma pauliI_one : pauliString (fun _ : Fin n => Pauli.I) = 1 := by
  ext a b
  simp only [pauliString, pauliEntry, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma xSubset_empty : xSubset (∅ : Finset (Fin n)) = 1 := by
  unfold xSubset; simp only [Finset.notMem_empty, if_false]; exact pauliI_one

lemma U_one (η : Fin n → ℝ) : U η * (1 : QMat n) * U η = 1 := by rw [Matrix.mul_one, U_sq]

lemma tr_conj_exp (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (P : Fin n → Pauli) :
    Matrix.trace (pauliString P * matrixExp (hamiltonian J h η)) =
      psign η P * Matrix.trace (pauliString P * matrixExp (hamiltonian J h (fun i => |η i|))) := by
  rw [trace_conj η, U_pauli, U_exp, U_ham, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma tr_conj_trot (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) (P : Fin n → Pauli) :
    Matrix.trace (pauliString P * trotter J h η M) =
      psign η P * Matrix.trace (pauliString P * trotter J h (fun i => |η i|) M) := by
  rw [trace_conj η, U_pauli, U_trotter, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma tr_conj_exp1 (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    Matrix.trace (matrixExp (hamiltonian J h η)) =
      Matrix.trace (matrixExp (hamiltonian J h (fun i => |η i|))) := by
  have := trace_conj η 1 (matrixExp (hamiltonian J h η))
  rw [U_one, U_exp, U_ham, Matrix.one_mul, Matrix.one_mul] at this
  exact this

lemma tr_conj_trot1 (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) :
    Matrix.trace (trotter J h η M) = Matrix.trace (trotter J h (fun i => |η i|) M) := by
  have := trace_conj η 1 (trotter J h η M)
  rw [U_one, U_trotter, Matrix.one_mul, Matrix.one_mul] at this
  exact this

lemma psign_sq (η : Fin n → ℝ) (P : Fin n → Pauli) : ‖psign η P‖ = 1 := by
  unfold psign
  rw [norm_prod]
  apply Finset.prod_eq_one; intro i _; split_ifs <;> simp

lemma yCount_xS (S : Finset (Fin n)) : yCount (fun i => if i ∈ S then Pauli.X else Pauli.I) = 0 := by
  unfold yCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; show ¬ (if i ∈ S then Pauli.X else Pauli.I) = Pauli.Y; split_ifs <;> simp

lemma real_traces (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h θ : Fin n → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (S : Finset (Fin n)) (M : ℕ) (hM : 3 ≤ M) :
    (Matrix.trace (xSubset S * matrixExp (hamiltonian J h θ))).im = 0 ∧
      (Matrix.trace (xSubset S * trotter J h θ M)).im = 0 := by
  obtain ⟨hC, -, -, -, h1, h2, -⟩ := prop_8 hn J hJ h θ hθ (fun i => if i ∈ S then Pauli.X else Pauli.I) M hM
  have hx : xSubset S = pauliString (fun i => if i ∈ S then Pauli.X else Pauli.I) := rfl
  rw [yCount_xS, pow_zero, one_mul] at h1 h2
  rw [hx]
  constructor
  · rw [h1, Complex.mul_im, hC]; simp
  · rw [h2, Complex.mul_im, hC]; simp

lemma theta_of_re (a b : ℂ) (ha : a.im = 0) (hb : b.im = 0) (ε : ℝ) (hε : 0 < ε)
    (h1 : a.re * Real.exp (-ε) ≤ b.re) (h2 : b.re ≤ a.re * Real.exp ε) :
    ∃ θ : ℝ, Real.exp (-ε) ≤ θ ∧ θ ≤ Real.exp ε ∧ b = (θ : ℂ) * a := by
  have hlt : Real.exp (-ε) < Real.exp ε := Real.exp_lt_exp.mpr (by linarith)
  have ha0 : 0 ≤ a.re := by
    by_contra hneg; push Not at hneg
    have := le_trans h1 h2
    nlinarith
  rcases ha0.eq_or_lt with hz | hp
  · have hb0 : b.re = 0 := by
      have := le_trans h1 h2
      rw [← hz] at h1 h2; simp at h1 h2; linarith
    refine ⟨1, by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith),
      by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith), ?_⟩
    apply Complex.ext <;> simp [ha, hb, hb0, ← hz]
  · refine ⟨b.re / a.re, by rw [le_div_iff₀ hp]; linarith, by rw [div_le_iff₀ hp]; linarith, ?_⟩
    apply Complex.ext
    · simp [ha]; field_simp
    · simp [ha, hb]

end TFIMPhaseDiagram.Classical.Y11

open TFIMPhaseDiagram.Classical Y11 in
theorem solution {n : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm)
    (h η : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (M : ℕ) (hM : 3 ≤ M)
    (h9 : (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4))
    (h10 : (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
      (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))))
    (q : Query n) (out : ℂ) (hout : GoodOutput (ε / 2) q out (trotterTarget J h η M q)) :
    GoodOutput ε q out (target J h η q) := by
  set aη : Fin n → ℝ := fun i => |η i| with haη_def
  have haη : ∀ i, 0 ≤ aη i := fun i => abs_nonneg _
  have hsum : ∑ i, |aη i| = ∑ i, |η i| := by simp [haη_def]
  have hmax : maxField aη = maxField η := by unfold maxField; simp [haη_def]
  have h9' : (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |aη i|) / (ε / 4) := by
    rw [hsum]; exact h9
  have hε4 : 0 < ε / 4 ∧ ε / 4 < 1 := ⟨by linarith, by linarith⟩
  have hε2 : 0 < ε / 2 ∧ ε / 2 < 1 := ⟨by linarith, by linarith⟩
  have hZ := prop_9 hn J hJ h aη haη ∅ (ε / 4) hε4 M hM h9'
  rw [xSubset_empty, Matrix.one_mul, Matrix.one_mul] at hZ
  have hZr := real_traces hn J hJ h aη haη ∅ M hM
  rw [xSubset_empty, Matrix.one_mul, Matrix.one_mul] at hZr
  obtain ⟨θ0, h0a, h0b, h0e⟩ := theta_of_re _ _ hZr.1 hZr.2 (ε / 4) hε4.1 hZ.1 hZ.2
  have hpart : partition J h η = Matrix.trace (matrixExp (hamiltonian J h aη)) := tr_conj_exp1 η J h
  have htrot : Matrix.trace (trotter J h η M) = Matrix.trace (trotter J h aη M) := tr_conj_trot1 η J h M
  have hexp : ∀ x y : ℝ, Real.exp x * Real.exp y = Real.exp (x + y) := fun x y => (Real.exp_add x y).symm
  cases q with
  | partition =>
    obtain ⟨θ1, h1a, h1b, h1e⟩ := hout
    simp only [trotterTarget] at h1e
    refine ⟨θ1 * θ0, ?_, ?_, ?_⟩
    · calc Real.exp (-ε) ≤ Real.exp (-(ε / 2)) * Real.exp (-(ε / 4)) := by
            rw [hexp]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ θ1 * θ0 := mul_le_mul h1a h0a (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h1a)
    · calc θ1 * θ0 ≤ Real.exp (ε / 2) * Real.exp (ε / 4) :=
            mul_le_mul h1b h0b (le_trans (Real.exp_pos _).le h0a) (Real.exp_pos _).le
        _ ≤ Real.exp ε := by rw [hexp]; exact Real.exp_le_exp.mpr (by linarith)
    · show out = ((θ1 * θ0 : ℝ) : ℂ) * partition J h η
      rw [h1e, htrot, h0e, hpart]; push_cast; ring
  | xSubset S =>
    obtain ⟨θ1, h1a, h1b, h1e⟩ := hout
    simp only [trotterTarget] at h1e
    have hS := prop_9 hn J hJ h aη haη S (ε / 4) hε4 M hM h9'
    have hSr := real_traces hn J hJ h aη haη S M hM
    obtain ⟨θS, hSa, hSb, hSe⟩ := theta_of_re _ _ hSr.1 hSr.2 (ε / 4) hε4.1 hS.1 hS.2
    have hx : xSubset S = pauliString (fun i => if i ∈ S then Pauli.X else Pauli.I) := rfl
    have ce1 := tr_conj_exp η J h (fun i => if i ∈ S then Pauli.X else Pauli.I)
    have ct1 := tr_conj_trot η J h M (fun i => if i ∈ S then Pauli.X else Pauli.I)
    rw [← hx] at ce1 ct1
    set s := psign η (fun i => if i ∈ S then Pauli.X else Pauli.I)
    set A := Matrix.trace (xSubset S * matrixExp (hamiltonian J h aη))
    set Z := Matrix.trace (matrixExp (hamiltonian J h aη))
    have hθ0 : (θ0 : ℂ) ≠ 0 := by
      have : 0 < θ0 := lt_of_lt_of_le (Real.exp_pos _) h0a
      exact_mod_cast this.ne'
    have htgt : target J h η (Query.xSubset S) = Z⁻¹ * (s * A) := by
      show Matrix.trace (xSubset S * density J h η) = _
      unfold density
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ce1, hpart]
    have h0pos : 0 < θ0 := lt_of_lt_of_le (Real.exp_pos _) h0a
    have hr1 : Real.exp (-(ε / 2)) ≤ θS / θ0 := by
      rw [le_div_iff₀ h0pos]
      calc Real.exp (-(ε / 2)) * θ0 ≤ Real.exp (-(ε / 2)) * Real.exp (ε / 4) :=
            mul_le_mul_of_nonneg_left h0b (Real.exp_pos _).le
        _ = Real.exp (-(ε / 4)) := by rw [hexp]; ring_nf
        _ ≤ θS := hSa
    have hr2 : θS / θ0 ≤ Real.exp (ε / 2) := by
      rw [div_le_iff₀ h0pos]
      calc θS ≤ Real.exp (ε / 4) := hSb
        _ = Real.exp (ε / 2) * Real.exp (-(ε / 4)) := by rw [hexp]; ring_nf
        _ ≤ Real.exp (ε / 2) * θ0 := mul_le_mul_of_nonneg_left h0a (Real.exp_pos _).le
    refine ⟨θ1 * (θS / θ0), ?_, ?_, ?_⟩
    · calc Real.exp (-ε) = Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) := by rw [hexp]; ring_nf
        _ ≤ θ1 * (θS / θ0) := mul_le_mul h1a hr1 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h1a)
    · calc θ1 * (θS / θ0) ≤ Real.exp (ε / 2) * Real.exp (ε / 2) :=
            mul_le_mul h1b hr2 (le_trans (Real.exp_pos _).le hr1) (Real.exp_pos _).le
        _ = Real.exp ε := by rw [hexp]; ring_nf
    · rw [h1e, htgt, ct1, htrot, hSe, h0e]
      push_cast
      field_simp
  | pauli P =>
    have hout' : ‖out - trotterTarget J h η M (Query.pauli P)‖ ≤ ε / 2 := hout
    simp only [trotterTarget] at hout'
    have hmax' : maxField aη = maxField η := hmax
    have h10' : let c := rowNorm J + maxField h + maxField aη
        (M : ℝ) ≥ 15 * max ((n : ℝ) * c / (ε / 2)) (Real.sqrt (((n : ℝ) * c) ^ 3 / (ε / 2))) := by
      intro c; simp only [c, hmax']; exact h10
    have hP := prop_10 hn J hJ h aη haη P (ε / 2) hε2 M hM h10'
    have ce1 := tr_conj_exp η J h P
    have ct1 := tr_conj_trot η J h M P
    set s := psign η P
    have hs : ‖s‖ = 1 := psign_sq η P
    have htgt : target J h η (Query.pauli P) = s * Matrix.trace (pauliString P * density J h aη) := by
      show Matrix.trace (pauliString P * density J h η) = _
      unfold density
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ce1, hpart, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      unfold partition; ring
    show ‖out - target J h η (Query.pauli P)‖ ≤ ε
    have hct : Matrix.trace (pauliString P * trotter J h η M) / Matrix.trace (trotter J h η M) =
        s * (Matrix.trace (pauliString P * trotter J h aη M) / Matrix.trace (trotter J h aη M)) := by
      rw [ct1, htrot]; ring
    rw [hct] at hout'
    rw [htgt]
    calc ‖out - s * Matrix.trace (pauliString P * density J h aη)‖
        ≤ ‖out - s * (Matrix.trace (pauliString P * trotter J h aη M) / Matrix.trace (trotter J h aη M))‖ +
          ‖s * (Matrix.trace (pauliString P * trotter J h aη M) / Matrix.trace (trotter J h aη M)) -
            s * Matrix.trace (pauliString P * density J h aη)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          rw [← mul_sub, norm_mul, hs, one_mul]; exact hP
      _ = ε := by ring
