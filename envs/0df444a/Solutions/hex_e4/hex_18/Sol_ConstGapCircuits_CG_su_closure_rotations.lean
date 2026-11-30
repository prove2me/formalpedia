-- Prove2me | solution 1 for ConstGapCircuits.CG.su_closure_rotations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:19:36.120262+00:00
-- url     : https://prove2.me/submissions/1b85fd89-2336-484c-b7a8-837e899384bc

import Theorems.hex_ba.hex_f1.Thm_LieTrotter_trotter_product
import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks

open scoped ComplexOrder
open ConstGapCircuits Matrix

noncomputable section

namespace SUG

variable {N : Type} [Fintype N] [DecidableEq N]

lemma exp_conj_unitary (V : unitary (Matrix N N ℂ)) (M : Matrix N N ℂ) :
    NormedSpace.exp ((V : Matrix N N ℂ) * M * star (V : Matrix N N ℂ))
      = (V : Matrix N N ℂ) * NormedSpace.exp M * star (V : Matrix N N ℂ) := by
  have h1 : star (V : Matrix N N ℂ) = (V : Matrix N N ℂ)⁻¹ :=
    (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem V.2)).symm
  have hu : IsUnit (V : Matrix N N ℂ) :=
    ⟨⟨V, star (V : Matrix N N ℂ), Unitary.mul_star_self_of_mem V.2,
      Unitary.star_mul_self_of_mem V.2⟩, rfl⟩
  rw [h1]
  exact Matrix.exp_conj _ _ hu

lemma exp_I_conj_diag (V : unitary (Matrix N N ℂ)) (μ : N → ℝ) :
    NormedSpace.exp (Complex.I • ((V : Matrix N N ℂ) * diagonal (fun j => (μ j : ℂ))
        * star (V : Matrix N N ℂ)))
      = (V : Matrix N N ℂ) * diagonal (fun j => Complex.exp (Complex.I * μ j))
        * star (V : Matrix N N ℂ) := by
  have : Complex.I • ((V : Matrix N N ℂ) * diagonal (fun j => (μ j : ℂ))
        * star (V : Matrix N N ℂ))
      = (V : Matrix N N ℂ) * diagonal (fun j => Complex.I * μ j) * star (V : Matrix N N ℂ) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [this, exp_conj_unitary, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [← Complex.exp_eq_exp_ℂ]

lemma herm_decomp {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix N N ℂ) * diagonal (fun j => (hA.eigenvalues j : ℂ))
      * star (hA.eigenvectorUnitary : Matrix N N ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma conj_diag_mem_SU (V : unitary (Matrix N N ℂ)) (μ : N → ℝ) (hμ : ∑ j, μ j = 0) :
    (V : Matrix N N ℂ) * diagonal (fun j => Complex.exp (Complex.I * μ j))
        * star (V : Matrix N N ℂ) ∈ specialUnitaryGroup N ℂ := by
  have hD : diagonal (fun j => Complex.exp (Complex.I * μ j)) ∈ unitaryGroup N ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_zero]; congr 1; ring
  have hV : (V : Matrix N N ℂ) ∈ unitaryGroup N ℂ := V.2
  have hVs : star (V : Matrix N N ℂ) ∈ unitaryGroup N ℂ := Unitary.star_mem hV
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨(unitaryGroup N ℂ).mul_mem ((unitaryGroup N ℂ).mul_mem hV hD) hVs, ?_⟩
  rw [det_mul, det_mul, mul_comm (det (V : Matrix N N ℂ)), mul_assoc, ← det_mul,
    Unitary.mul_star_self_of_mem V.2, det_one, mul_one, det_diagonal, ← Complex.exp_sum,
    ← Finset.mul_sum, ← Complex.ofReal_sum, hμ]
  simp

lemma expI_herm_mem_SU {A : Matrix N N ℂ} (hA : A.IsHermitian) (htr : A.trace = 0) :
    NormedSpace.exp (Complex.I • A) ∈ specialUnitaryGroup N ℂ := by
  have hs : ∑ j, hA.eigenvalues j = 0 := by
    have := hA.trace_eq_sum_eigenvalues
    have h2 : ((∑ j, hA.eigenvalues j : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]; rw [htr] at this; exact this.symm
    exact_mod_cast h2
  have e : NormedSpace.exp (Complex.I • A) = (hA.eigenvectorUnitary : Matrix N N ℂ)
      * diagonal (fun j => Complex.exp (Complex.I * hA.eigenvalues j))
      * star (hA.eigenvectorUnitary : Matrix N N ℂ) := by
    conv_lhs => rw [herm_decomp hA]
    exact exp_I_conj_diag _ _
  rw [e]
  exact conj_diag_mem_SU _ _ hs

open scoped Matrix.Norms.L2Operator in
lemma exists_herm_exp (u : unitary (Matrix N N ℂ)) :
    ∃ A : Matrix N N ℂ, A.IsHermitian ∧ NormedSpace.exp (Complex.I • A) = (u : Matrix N N ℂ) := by
  refine ⟨cfc (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) (u : Matrix N N ℂ), ?_, ?_⟩
  · exact IsSelfAdjoint.cfc_arg (u : Matrix N N ℂ)
  · have hfin := Matrix.finite_spectrum (u : Matrix N N ℂ)
    have hc1 : ContinuousOn (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) (spectrum ℂ (u : Matrix N N ℂ)) :=
      hfin.continuousOn _
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Matrix N N ℂ)]
    refine cfc_congr fun y hy ↦ ?_
    have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
    have := Complex.norm_mul_exp_arg_mul_I y
    rw [hy₁] at this
    simp only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
    rw [mul_comm]; simpa using this

open scoped Matrix.Norms.L2Operator in
lemma trotter_mat [Nonempty N] (A B : Matrix N N ℂ) :
    Filter.Tendsto (fun m : ℕ => (NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)) ^ m)
      Filter.atTop (nhds (NormedSpace.exp (A + B))) :=
  LieTrotter.trotter_product A B

lemma ps_herm (a : Fin 4) : (pauliSingle a)ᴴ = pauliSingle a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliSingle]

lemma ps_sq (a : Fin 4) : pauliSingle a * pauliSingle a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, Matrix.mul_apply, Fin.sum_univ_two]

lemma ps_trace (a : Fin 4) (ha : a ≠ 0) : (pauliSingle a).trace = 0 := by
  fin_cases a <;> simp_all [pauliSingle, Matrix.trace, Fin.sum_univ_two]

lemma ps_complete (b c d e : Fin 2) : ∑ a : Fin 4, pauliSingle a b c * pauliSingle a d e
    = 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) b e * (1 : Matrix (Fin 2) (Fin 2) ℂ) c d := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp [Fin.sum_univ_four, pauliSingle] <;> norm_num

lemma one_tensor {n : ℕ} (x y : Qubits n) :
    (1 : Mat n) x y = ∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) := by
  by_cases h : x = y
  · subst h; simp
  · rw [one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) = 0 from one_apply_ne hi)).symm

lemma pauli_mul {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = fun x y => ∏ i, (pauliSingle (p i) * pauliSingle (q i)) (x i) (y i) := by
  ext x y
  simp only [Matrix.mul_apply, pauli]
  rw [Fintype.prod_sum]
  simp_rw [← Finset.prod_mul_distrib]

lemma pauli_sq {n : ℕ} (p : Fin n → Fin 4) : pauli p * pauli p = 1 := by
  rw [pauli_mul]
  ext x y
  simp only [ps_sq]
  exact (one_tensor x y).symm

lemma pauli_herm {n : ℕ} (p : Fin n → Fin 4) : (pauli p).IsHermitian := by
  have h : ∀ a (b c : Fin 2), star (pauliSingle a c b) = pauliSingle a b c := fun a b c => by
    simpa [conjTranspose_apply] using congrFun (congrFun (ps_herm a) b) c
  ext x y
  simp only [conjTranspose_apply, pauli, star_prod, h]

lemma pauli_trace {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) : (pauli p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, pauli]
  rw [show (∑ x : Qubits n, ∏ i, pauliSingle (p i) (x i) (x i)) = ∏ i, ∑ c : Fin 2, pauliSingle (p i) c c
    from (Fintype.prod_sum (fun i (c : Fin 2) => pauliSingle (p i) c c)).symm]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ps_trace _ hi)

lemma pauli_zero {n : ℕ} : pauli (0 : Fin n → Fin 4) = 1 := by
  ext x y
  rw [one_tensor]
  simp [pauli, pauliSingle]

lemma pauli_complete_entry {n : ℕ} (u v x y : Qubits n) :
    ∑ p : Fin n → Fin 4, pauli p u v * pauli p x y
      = 2 ^ n * (1 : Mat n) u y * (1 : Mat n) v x := by
  simp only [pauli]
  simp_rw [← Finset.prod_mul_distrib]
  rw [show (∑ p : Fin n → Fin 4, ∏ i, pauliSingle (p i) (u i) (v i) * pauliSingle (p i) (x i) (y i))
      = ∏ i, ∑ a : Fin 4, pauliSingle a (u i) (v i) * pauliSingle a (x i) (y i)
    from (Fintype.prod_sum (fun i (a : Fin 4) => pauliSingle a (u i) (v i) * pauliSingle a (x i) (y i))).symm]
  simp_rw [ps_complete]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← one_tensor, ← one_tensor]

lemma pauli_completeness {n : ℕ} (A : Mat n) :
    ∑ p : Fin n → Fin 4, (pauli p * A).trace • pauli p = (2 ^ n : ℂ) • A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  calc ∑ p : Fin n → Fin 4, (∑ u, ∑ v, pauli p u v * A v u) * pauli p x y
      = ∑ u, ∑ v, A v u * ∑ p : Fin n → Fin 4, pauli p u v * pauli p x y := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        refine Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ u, ∑ v, A v u * (2 ^ n * (1 : Mat n) u y * (1 : Mat n) v x) := by
        simp_rw [pauli_complete_entry]
    _ = 2 ^ n * A x y := by
        simp [Matrix.one_apply, mul_comm]

lemma trace_real_of_herm {n : ℕ} (p : Fin n → Fin 4) {A : Mat n} (hA : A.IsHermitian) :
    (((pauli p * A).trace.re : ℝ) : ℂ) = (pauli p * A).trace := by
  have : star (pauli p * A).trace = (pauli p * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, (pauli_herm p).eq, trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp this

lemma herm_exists_decomp {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    ∃ (V : unitary (Matrix N N ℂ)) (μ : N → ℝ),
      A = (V : Matrix N N ℂ) * diagonal (fun j => (μ j : ℂ)) * star (V : Matrix N N ℂ) :=
  ⟨_, _, herm_decomp hA⟩

lemma trace_conj_diag (V : unitary (Matrix N N ℂ)) (μ : N → ℝ) :
    ((V : Matrix N N ℂ) * diagonal (fun j => (μ j : ℂ)) * star (V : Matrix N N ℂ)).trace
      = ((∑ j, μ j : ℝ) : ℂ) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem V.2, Matrix.one_mul,
    trace_diagonal, Complex.ofReal_sum]

lemma conj_diag_herm (V : unitary (Matrix N N ℂ)) (μ : N → ℝ) :
    ((V : Matrix N N ℂ) * diagonal (fun j => (μ j : ℂ)) * star (V : Matrix N N ℂ)).IsHermitian := by
  have hstar : (star fun j => (μ j : ℂ)) = fun j => (μ j : ℂ) := by
    funext j; rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [IsHermitian]
  simp [conjTranspose_mul, Matrix.mul_assoc, hstar, star_eq_conjTranspose]

lemma rotation_eq_exp {n : ℕ} (p : Fin n → Fin 4) (t : ℝ) :
    rotation p t = NormedSpace.exp (Complex.I • ((t : ℂ) • pauli p)) := by
  obtain ⟨V, μ, hdec⟩ := herm_exists_decomp (pauli_herm p)
  have e1 : star (V : Mat n) * V = 1 := Unitary.star_mul_self_of_mem V.2
  have e2 : (V : Mat n) * star (V : Mat n) = 1 := Unitary.mul_star_self_of_mem V.2
  have hcancel : ∀ X : Mat n, star (V : Mat n) * ((V : Mat n) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have hDD : diagonal (fun j => (μ j : ℂ)) * diagonal (fun j => (μ j : ℂ)) = 1 := by
    have h := pauli_sq p
    rw [hdec] at h
    have h2 := congrArg (fun M => star (V : Mat n) * M * V) h
    simp only [Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_one, e1] at h2
    exact h2
  have hμ : ∀ j, μ j = 1 ∨ μ j = -1 := fun j => by
    have h := congrFun (congrFun hDD j) j
    rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h
    exact mul_self_eq_one_iff.mp (by exact_mod_cast h)
  have hL : rotation p t = (V : Mat n) * diagonal (fun j => (Real.cos t : ℂ)
      + Complex.I * Real.sin t * μ j) * star (V : Mat n) := by
    have hd : diagonal (fun j => (Real.cos t : ℂ) + Complex.I * Real.sin t * μ j)
        = (Real.cos t : ℂ) • (1 : Mat n) + (Complex.I * Real.sin t) • diagonal (fun j => (μ j : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h, diagonal_apply, one_apply, mul_assoc]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, e2, ← hdec]
    rfl
  have hR : Complex.I • ((t : ℂ) • pauli p) = Complex.I • ((V : Mat n)
      * diagonal (fun j => ((t * μ j : ℝ) : ℂ)) * star (V : Mat n)) := by
    congr 1
    rw [hdec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  have hfg : (fun j => (Real.cos t : ℂ) + Complex.I * Real.sin t * μ j)
      = (fun j => Complex.exp (Complex.I * ((t * μ j : ℝ) : ℂ))) := by
    funext j
    rcases hμ j with h | h <;> rw [h]
    · rw [mul_one, show Complex.I * ((t : ℝ) : ℂ) = (t : ℂ) * Complex.I from mul_comm _ _,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    · rw [show Complex.I * ((t * -1 : ℝ) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
  rw [hR, exp_I_conj_diag, hL, hfg]

lemma su_eq_exp_traceless [Nonempty N] (U : Matrix N N ℂ) (hU : U ∈ specialUnitaryGroup N ℂ) :
    ∃ A : Matrix N N ℂ, A.IsHermitian ∧ A.trace = 0 ∧ NormedSpace.exp (Complex.I • A) = U := by
  rw [mem_specialUnitaryGroup_iff] at hU
  obtain ⟨A0, hA0, hexp⟩ := exists_herm_exp ⟨U, hU.1⟩
  obtain ⟨V, μ, hdec⟩ := herm_exists_decomp hA0
  rw [hdec, exp_I_conj_diag] at hexp
  replace hexp : (V : Matrix N N ℂ) * diagonal (fun j => Complex.exp (Complex.I * μ j))
      * star (V : Matrix N N ℂ) = U := hexp
  have e2 : (V : Matrix N N ℂ) * star (V : Matrix N N ℂ) = 1 := Unitary.mul_star_self_of_mem V.2
  have hdet : ∏ j, Complex.exp (Complex.I * μ j) = 1 := by
    have h := hU.2
    rw [← hexp] at h
    rw [det_mul, det_mul, mul_comm (det (V : Matrix N N ℂ)), mul_assoc, ← det_mul, e2, det_one,
      mul_one, det_diagonal] at h
    exact h
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, Complex.exp_eq_one_iff] at hdet
  obtain ⟨k, hk⟩ := hdet
  have hk' : ∑ j, μ j = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  obtain ⟨j0⟩ := ‹Nonempty N›
  refine ⟨(V : Matrix N N ℂ) * diagonal (fun j => ((μ j - if j = j0 then k * (2 * Real.pi) else 0 : ℝ) : ℂ))
      * star (V : Matrix N N ℂ), conj_diag_herm _ _, ?_, ?_⟩
  · rw [trace_conj_diag, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hk']
    simp
  · rw [exp_I_conj_diag, ← hexp]
    congr 3
    funext j
    by_cases h : j = j0
    · simp only [h, if_true]
      rw [show Complex.I * ((μ j0 - k * (2 * Real.pi) : ℝ) : ℂ)
          = Complex.I * (μ j0 : ℂ) - k * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    · simp [h]

end SUG

open SUG in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (Subgroup.closure {U : SU n | ∃ p : PauliIndex n, ∃ θ : ℝ, (U : Mat n) = rotation p.val θ}).topologicalClosure
      = ⊤ := by
  set H := (Subgroup.closure {U : SU n | ∃ p : PauliIndex n, ∃ θ : ℝ,
    (U : Mat n) = rotation p.val θ}).topologicalClosure with hHdef
  let T : Submonoid (Mat n) := H.toSubmonoid.map (specialUnitaryGroup (Qubits n) ℂ).subtype
  have hTc : IsClosed (T : Set (Mat n)) := by
    have : (T : Set (Mat n)) = Subtype.val '' (H : Set (SU n)) := by
      simp [T, Submonoid.coe_map]
    rw [this]
    have hH : IsClosed (H : Set (SU n)) := Subgroup.isClosed_topologicalClosure _
    exact (su_isClosed n).isClosedEmbedding_subtypeVal.isClosedMap _ hH
  let L : Submodule ℝ (Mat n) :=
    { carrier := {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ T}
      add_mem' := fun {X Y} hX hY t => by
        have hlim := trotter_mat (t • X) (t • Y)
        rw [← smul_add] at hlim
        refine hTc.mem_of_tendsto hlim
          (Filter.Eventually.of_forall fun m => T.pow_mem (T.mul_mem ?_ ?_) m)
        · rw [smul_smul]; exact hX _
        · rw [smul_smul]; exact hY _
      zero_mem' := fun t => by
        rw [smul_zero, NormedSpace.exp_zero]; exact T.one_mem
      smul_mem' := fun c X hX t => by
        show NormedSpace.exp (t • c • X) ∈ T
        rw [smul_smul]; exact hX _ }
  have hrs : ∀ (r : ℝ) (M : Mat n), r • M = (r : ℂ) • M := fun r M => by
    ext i j; simp [Complex.real_smul]
  have hgen : ∀ p : PauliIndex n, Complex.I • pauli p.val ∈ L := fun p t => by
    have hrot : NormedSpace.exp (t • (Complex.I • pauli p.val)) = rotation p.val t := by
      rw [rotation_eq_exp, hrs, smul_comm]
    have hherm : ((t : ℂ) • pauli p.val).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, (pauli_herm _).eq, Complex.star_def, Complex.conj_ofReal]
    have htr : ((t : ℂ) • pauli p.val).trace = 0 := by
      rw [trace_smul, pauli_trace _ p.2, smul_zero]
    have hmem : rotation p.val t ∈ specialUnitaryGroup (Qubits n) ℂ := by
      rw [rotation_eq_exp]; exact expI_herm_mem_SU hherm htr
    rw [hrot]
    refine Submonoid.mem_map.mpr ⟨⟨rotation p.val t, hmem⟩, ?_, rfl⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨p, t, rfl⟩)
  have hspan : ∀ A : Mat n, A.IsHermitian → A.trace = 0 → Complex.I • A ∈ L := by
    intro A hA htr
    have hterm : ∀ p : Fin n → Fin 4,
        (((2 : ℝ) ^ n)⁻¹ * (pauli p * A).trace.re) • (Complex.I • pauli p)
          = (((2 : ℂ) ^ n)⁻¹ * Complex.I) • ((pauli p * A).trace • pauli p) := by
      intro p
      rw [hrs, smul_smul, smul_smul]
      congr 1
      push_cast
      rw [trace_real_of_herm p hA]
      ring
    have hdecomp : Complex.I • A = ∑ p : Fin n → Fin 4,
        (((2 : ℝ) ^ n)⁻¹ * (pauli p * A).trace.re) • (Complex.I • pauli p) := by
      simp_rw [hterm]
      rw [← Finset.smul_sum, pauli_completeness, smul_smul]
      congr 1
      field_simp
    rw [hdecomp]
    refine L.sum_mem fun p _ => ?_
    by_cases hp : p = 0
    · subst hp
      rw [pauli_zero, Matrix.one_mul, htr]
      simp only [Complex.zero_re, mul_zero, zero_smul]
      exact L.zero_mem
    · exact L.smul_mem _ (hgen ⟨p, hp⟩)
  rw [eq_top_iff]
  rintro U -
  obtain ⟨A, hA, htr, hexp⟩ := su_eq_exp_traceless (U : Mat n) U.2
  have h1 := hspan A hA htr 1
  rw [one_smul, hexp] at h1
  obtain ⟨W, hW, hWU⟩ := Submonoid.mem_map.mp h1
  have hWU' : W = U := Subtype.ext hWU
  rw [← hWU']
  exact hW
