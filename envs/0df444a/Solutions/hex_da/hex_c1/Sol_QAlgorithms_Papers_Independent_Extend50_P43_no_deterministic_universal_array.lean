-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P43.no_deterministic_universal_array
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T16:23:59.305459+00:00
-- url     : https://prove2.me/submissions/cd85a386-d17d-440a-9521-8a8220922b5a

import Definitions.hex_dc.hex_b4.Def_QAlgorithms_Papers_Independent_Extend50_P43

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P43
open scoped Matrix ComplexConjugate

theorem p43_inner_act {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (x y : EuclideanSpace ℂ I) :
    inner ℂ (act U x) (act U y) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [act, WithLp.ofLp_toLp, Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec,
    dotProduct_comm]

theorem p43_inner_tensor {I J : Type*} [Fintype I] [Fintype J]
    (a c : EuclideanSpace ℂ I) (b d : EuclideanSpace ℂ J) :
    inner ℂ (tensorVec a b) (tensorVec c d) = inner ℂ a c * inner ℂ b d := by
  simp only [PiLp.inner_apply, tensorVec, RCLike.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem p43_eq_of_inner_eq_one {J : Type*} [Fintype J] (q1 q2 : EuclideanSpace ℂ J)
    (h1 : ‖q1‖ = 1) (h2 : ‖q2‖ = 1) (h : inner ℂ q1 q2 = 1) : q1 = q2 := by
  have hn : ‖q1 - q2‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, h1, h2, h]
    simp
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hn))

theorem p43_key {m n : ℕ}
    (G : Matrix (Qubits m × Qubits n) (Qubits m × Qubits n) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Qubits m × Qubits n) ℂ)
    (U : Matrix (Qubits m) (Qubits m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits m) ℂ)
    (P : EuclideanSpace ℂ (Qubits n)) (hP : IsState P)
    (d1 d2 : EuclideanSpace ℂ (Qubits m)) (hd : inner ℂ d1 d2 ≠ 0)
    (q1 q2 : EuclideanSpace ℂ (Qubits n)) (hq1 : IsState q1) (hq2 : IsState q2)
    (e1 : act G (tensorVec d1 P) = tensorVec (act U d1) q1)
    (e2 : act G (tensorVec d2 P) = tensorVec (act U d2) q2) : q1 = q2 := by
  have hGs : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
  have hUs : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h := p43_inner_act G hGs (tensorVec d1 P) (tensorVec d2 P)
  rw [e1, e2, p43_inner_tensor, p43_inner_tensor, p43_inner_act U hUs] at h
  have hPP : inner ℂ P P = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, show ‖P‖ = 1 from hP]; simp
  rw [hPP, mul_one] at h
  have : inner ℂ q1 q2 = (1 : ℂ) := by
    have := mul_left_cancel₀ hd (h.trans (mul_one _).symm)
    exact this
  exact p43_eq_of_inner_eq_one q1 q2 hq1 hq2 this

theorem p43_opi (m n : ℕ)
    (G : Matrix (Qubits m × Qubits n) (Qubits m × Qubits n) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Qubits m × Qubits n) ℂ)
    (U : Matrix (Qubits m) (Qubits m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits m) ℂ)
    (P : EuclideanSpace ℂ (Qubits n)) (hImplements : ImplementsProgramUnitary G U P) :
    ∃ q : EuclideanSpace ℂ (Qubits n), IsState q ∧
      ∀ d : EuclideanSpace ℂ (Qubits m), IsState d →
        act G (tensorVec d P) = tensorVec (act U d) q := by
  obtain ⟨hP, hImp⟩ := hImplements
  set d0 : EuclideanSpace ℂ (Qubits m) := ket (fun _ => false) with hd0
  have hd0s : IsState d0 := by simp [IsState, hd0, ket]
  obtain ⟨q, hq, e0⟩ := hImp d0 hd0s
  refine ⟨q, hq, fun d hd => ?_⟩
  obtain ⟨qd, hqd, ed⟩ := hImp d hd
  suffices qd = q by rw [← this]; exact ed
  by_cases h : inner ℂ d d0 = 0
  · -- route through the superposition (d0 + d)/√2
    set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    set e : EuclideanSpace ℂ (Qubits m) := s • (d0 + d)
    have h' : inner ℂ d0 d = 0 := by rw [← inner_conj_symm, h]; simp
    have hs2 : (s * conj s : ℂ) = 1 / 2 := by
      simp only [s, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
    have hdd : inner ℂ d d = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, show ‖d‖ = 1 from hd]; simp
    have hd0d0 : inner ℂ d0 d0 = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, show ‖d0‖ = 1 from hd0s]; simp
    have hsne : s ≠ 0 := by simp [s]
    have hes : IsState e := by
      have : inner ℂ e e = (1 : ℂ) := by
        simp only [e, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          h, h', hdd, hd0d0]
        linear_combination (2 : ℂ) * hs2
      have h2 : ((‖e‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← this, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h3 : ‖e‖ ^ 2 = 1 := by exact_mod_cast h2
      have := (pow_eq_one_iff_of_nonneg (norm_nonneg e) (by norm_num)).mp h3
      exact this
    obtain ⟨qe, hqe, ee⟩ := hImp e hes
    have i1 : inner ℂ e d0 ≠ 0 := by
      simp only [e, inner_smul_left, inner_add_left, h, hd0d0]
      simp [hsne]
    have i2 : inner ℂ d e ≠ 0 := by
      simp only [e, inner_smul_right, inner_add_right, h, hdd]
      simp [hsne]
    have a1 := p43_key G hG U hU P hP e d0 i1 qe q hqe hq ee e0
    have a2 := p43_key G hG U hU P hP d e i2 qd qe hqd hqe ed ee
    rw [a2, a1]
  · exact p43_key G hG U hU P hP d d0 h qd q hqd hq ed e0

theorem p43_diag_unitary {m : ℕ} (f : Qubits m → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    Matrix.diagonal f ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf i]
  simp

theorem p43_act_diag_ket {m : ℕ} (f : Qubits m → ℂ) (i : Qubits m) :
    act (Matrix.diagonal f) (ket i) = f i • ket i := by
  ext j
  simp only [act, ket, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem p43_inner_ket {m : ℕ} (i : Qubits m) : inner ℂ (ket i) (ket i) = (1 : ℂ) := by
  simp [ket]

theorem p43_orth {m n : ℕ}
    (G : Matrix (Qubits m × Qubits n) (Qubits m × Qubits n) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Qubits m × Qubits n) ℂ)
    (e0 t : Qubits m) (het : e0 ≠ t) (z w : ℂ) (hz : ‖z‖ = 1) (hzw : z ≠ w)
    (Pz Pw qz qw : EuclideanSpace ℂ (Qubits n))
    (ez : ∀ d : EuclideanSpace ℂ (Qubits m), IsState d →
      act G (tensorVec d Pz) = tensorVec (act (Matrix.diagonal fun i => if i = t then z else 1) d) qz)
    (ew : ∀ d : EuclideanSpace ℂ (Qubits m), IsState d →
      act G (tensorVec d Pw) = tensorVec (act (Matrix.diagonal fun i => if i = t then w else 1) d) qw) :
    inner ℂ Pz Pw = 0 := by
  have hGs : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
  have hs : ∀ i : Qubits m, IsState (ket i) := fun i => by simp [IsState, ket]
  have key : ∀ i : Qubits m, inner ℂ Pz Pw =
      inner ℂ ((if i = t then z else 1) • ket i) ((if i = t then w else 1) • ket i) *
        inner ℂ qz qw := by
    intro i
    have h := p43_inner_act G hGs (tensorVec (ket i) Pz) (tensorVec (ket i) Pw)
    rw [ez _ (hs i), ew _ (hs i), p43_inner_tensor, p43_inner_tensor, p43_act_diag_ket,
      p43_act_diag_ket, p43_inner_ket, one_mul] at h
    exact h.symm
  have k0 := key e0
  have k1 := key t
  simp only [het, if_false, if_true, one_smul, p43_inner_ket, one_mul, inner_smul_left,
    inner_smul_right, mul_one] at k0 k1
  have hzc : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hne : (starRingEnd ℂ) z * w ≠ 1 := by
    intro h
    apply hzw
    calc z = z * ((starRingEnd ℂ) z * w) := by rw [h, mul_one]
      _ = ((starRingEnd ℂ) z * z) * w := by ring
      _ = w := by rw [hzc, one_mul]
  have : inner ℂ Pz Pw * (1 - (starRingEnd ℂ) z * w) = 0 := by
    linear_combination (-((starRingEnd ℂ) z * w)) * k0 + k1
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h).symm hne

theorem solution (m n : ℕ) (hm : 1 ≤ m)
    (G : Matrix (Qubits m × Qubits n) (Qubits m × Qubits n) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Qubits m × Qubits n) ℂ) :
    ¬ (∀ U : Matrix (Qubits m) (Qubits m) ℂ,
      U ∈ Matrix.unitaryGroup (Qubits m) ℂ →
        ∃ P : EuclideanSpace ℂ (Qubits n), ImplementsProgramUnitary G U P) := by
  intro hall
  set N := Fintype.card (Qubits n)
  set e0 : Qubits m := fun _ => false
  set t : Qubits m := fun _ => true
  have het : e0 ≠ t := by
    intro h
    have := congrFun h ⟨0, hm⟩
    simp [e0, t] at this
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℕ))) (N + 1) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℕ))
  let z : Fin (N + 1) → ℂ := fun k => ζ ^ (k : ℕ)
  have hz : ∀ k, ‖z k‖ = 1 := fun k => by
    simp only [z, norm_pow, hprim.norm'_eq_one (by omega), one_pow]
  have hzinj : Function.Injective z := by
    intro a b h
    exact Fin.ext (hprim.pow_inj a.isLt b.isLt h)
  let U : Fin (N + 1) → Matrix (Qubits m) (Qubits m) ℂ :=
    fun k => Matrix.diagonal fun i => if i = t then z k else 1
  have hU : ∀ k, U k ∈ Matrix.unitaryGroup (Qubits m) ℂ := fun k =>
    p43_diag_unitary _ fun i => by split_ifs <;> simp [hz]
  choose P hP using fun k => hall (U k) (hU k)
  choose q _ hq using fun k => p43_opi m n G hG (U k) (hU k) (P k) (hP k)
  have hon : Orthonormal ℂ P := by
    refine ⟨fun k => (hP k).1, fun a b hab => ?_⟩
    exact p43_orth G hG e0 t het (z a) (z b) (hz a) (fun h => hab (hzinj h))
      (P a) (P b) (q a) (q b) (hq a) (hq b)
  have hcard := hon.linearIndependent.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_fin] at hcard
  omega
