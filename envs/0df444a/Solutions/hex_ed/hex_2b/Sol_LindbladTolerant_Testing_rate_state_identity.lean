-- Prove2me | solution 1 for LindbladTolerant.Testing.rate_state_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:17.084147+00:00
-- url     : https://prove2.me/submissions/abf91b1f-f71e-4017-8c3b-73d7bb276347

import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable abbrev sq (I : Type) [Fintype I] : ℂ := ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)
lemma star_sq : star (sq I) = sq I := by simp [sq]
lemma sq_mul_sq : sq I * sq I = (Fintype.card I : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
lemma sq_ne_zero [Nonempty I] : sq I ≠ 0 := by
  intro h
  have h2 := (sq_mul_sq (I := I))
  rw [h, zero_mul] at h2
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  exact this h2.symm
lemma card_ne_zero' [Nonempty I] : (Fintype.card I : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := I)).ne'
lemma ket_apply (x : Op I) (i : I × I) : ket x i = x i.1 i.2 / sq I := rfl
lemma phi_apply (i : I × I) : (phi : I × I → ℂ) i = (if i.1 = i.2 then 1 else 0) / sq I := by
  simp [phi, ket_apply, Matrix.one_apply]
lemma phi_norm [Nonempty I] : ∑ k : I × I, star ((phi : I × I → ℂ) k) * phi k = 1 := by
  have hs := sq_ne_zero (I := I)
  simp only [phi_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star ((if a = b then (1:ℂ) else 0)) / sq I *
      ((if a = b then 1 else 0) / sq I) = 1 / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; field_simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const, Finset.card_univ, sq_mul_sq]
  simp [card_ne_zero' (I := I)]
lemma phiProj_mul_outer_left [Nonempty I] (v : I × I → ℂ) :
    outer v phi * (phiProjector : Op (I × I)) = outer v phi := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector]
  calc ∑ k, v i * star (phi k) * (phi k * star (phi j))
      = v i * (∑ k, star ((phi : I × I → ℂ) k) * phi k) * star (phi j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = v i * star (phi j) := by rw [phi_norm]; ring
lemma phiProj_mul_outer_right [Nonempty I] (w : I × I → ℂ) :
    (phiProjector : Op (I × I)) * outer phi w = outer phi w := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector]
  calc ∑ k, phi i * star (phi k) * (phi k * star (w j))
      = phi i * (∑ k, star ((phi : I × I → ℂ) k) * phi k) * star (w j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = phi i * star (w j) := by rw [phi_norm]; ring
lemma outer_phi_mul_Pi [Nonempty I] (v : I × I → ℂ) :
    outer v phi * (orthogonalProjector : Op (I × I)) = 0 := by
  rw [orthogonalProjector, Matrix.mul_sub, Matrix.mul_one, phiProj_mul_outer_left, sub_self]
lemma Pi_mul_outer_phi [Nonempty I] (w : I × I → ℂ) :
    (orthogonalProjector : Op (I × I)) * outer phi w = 0 := by
  rw [orthogonalProjector, Matrix.sub_mul, Matrix.one_mul, phiProj_mul_outer_right, sub_self]
lemma inner_phi_ket (L : Op I) (hL : L.trace = 0) :
    ∑ k, star ((phi : I × I → ℂ) k) * ket L k = 0 := by
  simp only [phi_apply, ket_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star (if a = b then (1:ℂ) else 0) / sq I * (L a b / sq I)
      = L a a / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.sum_div]
  have : ∑ a, L a a = L.trace := rfl
  rw [this, hL, zero_div]
lemma phiProj_mul_outer_ket (L : Op I) (hL : L.trace = 0) :
    (phiProjector : Op (I × I)) * outer (ket L) (ket L) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector, Matrix.zero_apply]
  have h := inner_phi_ket L hL
  calc ∑ k, (phi : I × I → ℂ) i * star (phi k) * (ket L k * star (ket L j))
      = phi i * (∑ k, star ((phi : I × I → ℂ) k) * ket L k) * star (ket L j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = 0 := by rw [h]; ring
lemma outer_ket_mul_phiProj (L : Op I) (hL : L.trace = 0) :
    outer (ket L) (ket L) * (phiProjector : Op (I × I)) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outer, phiProjector, Matrix.zero_apply]
  have h := inner_phi_ket L hL
  have h' : ∑ k, star (ket L k) * (phi : I × I → ℂ) k = 0 := by
    have := congrArg star h
    rw [star_sum] at this
    simpa [mul_comm] using this
  calc ∑ k, ket L i * star (ket L k) * ((phi : I × I → ℂ) k * star (phi j))
      = ket L i * (∑ k, star (ket L k) * (phi : I × I → ℂ) k) * star (phi j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; congr 1; ext k; ring
    _ = 0 := by rw [h']; ring
lemma Pi_mul_outer_ket (L : Op I) (hL : L.trace = 0) :
    (orthogonalProjector : Op (I × I)) * outer (ket L) (ket L) = outer (ket L) (ket L) := by
  rw [orthogonalProjector, Matrix.sub_mul, Matrix.one_mul, phiProj_mul_outer_ket L hL, sub_zero]
lemma outer_ket_mul_Pi (L : Op I) (hL : L.trace = 0) :
    outer (ket L) (ket L) * (orthogonalProjector : Op (I × I)) = outer (ket L) (ket L) := by
  rw [orthogonalProjector, Matrix.mul_sub, Matrix.mul_one, outer_ket_mul_phiProj L hL, sub_zero]
lemma choi_add (g h : Super I I) : choi (g + h) = choi g + choi h := by
  ext i j; simp [choi, add_div]
lemma choi_sub (g h : Super I I) : choi (g - h) = choi g - choi h := by
  ext i j; simp [choi, sub_div]
lemma choi_smul (c : ℂ) (g : Super I I) : choi (c • g) = c • choi g := by
  ext i j; simp [choi, mul_div_assoc]
lemma choi_sum {α : Type} (s : Finset α) (f : α → Super I I) :
    choi (∑ a ∈ s, f a) = ∑ a ∈ s, choi (f a) := by
  ext i j; simp [choi, Matrix.sum_apply, Finset.sum_div]
lemma choi_conjugation (l : Op I) : choi (conjugation l) = outer (ket l) (ket l) := by
  ext i j
  simp only [choi, conjugation, outer, ket_apply, star_div₀, star_sq]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · field_simp
lemma choi_leftRight_one (a : Op I) : choi (leftRight a 1) = outer (ket a) phi := by
  ext i j
  simp only [choi, leftRight, outer, ket_apply, phi_apply, star_div₀, star_sq, Matrix.one_apply]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · by_cases hj : j.1 = j.2
    · simp [hj]; field_simp
    · simp [hj, Ne.symm hj]
lemma choi_one_leftRight (b : Op I) : choi (leftRight 1 b) = outer phi (ket bᴴ) := by
  ext i j
  simp only [choi, leftRight, outer, ket_apply, phi_apply, star_div₀, star_sq, Matrix.one_apply,
    Matrix.conjTranspose_apply, star_star]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · simp [h]
  · by_cases hi : i.1 = i.2
    · simp [hi]; field_simp
    · simp [hi]
lemma Pi_choi_leftRight_one [Nonempty I] (a : Op I) :
    (orthogonalProjector : Op (I × I)) * choi (leftRight a 1) * orthogonalProjector = 0 := by
  rw [choi_leftRight_one, Matrix.mul_assoc, outer_phi_mul_Pi, Matrix.mul_zero]
lemma Pi_choi_one_leftRight [Nonempty I] (b : Op I) :
    (orthogonalProjector : Op (I × I)) * choi (leftRight 1 b) * orthogonalProjector = 0 := by
  rw [choi_one_leftRight, Pi_mul_outer_phi, Matrix.zero_mul]
lemma Pi_choi_conj (l : Op I) (hl : l.trace = 0) :
    (orthogonalProjector : Op (I × I)) * choi (conjugation l) * orthogonalProjector =
      outer (ket l) (ket l) := by
  rw [choi_conjugation, Pi_mul_outer_ket l hl, outer_ket_mul_Pi l hl]
lemma inverseChoi_add (c d : Op (I × I)) : inverseChoi (c + d) = inverseChoi c + inverseChoi d := by
  ext i j; simp [inverseChoi, mul_add]
lemma inverseChoi_sum {α : Type} (s : Finset α) (f : α → Op (I × I)) :
    inverseChoi (∑ a ∈ s, f a) = ∑ a ∈ s, inverseChoi (f a) := by
  ext i j; simp [inverseChoi, Matrix.sum_apply, Finset.mul_sum]
lemma inverseChoi_outer_ket (l : Op I) : inverseChoi (outer (ket l) (ket l)) = conjugation l := by
  ext i j
  simp only [inverseChoi, conjugation, outer, ket_apply, star_div₀, star_sq]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · 
    have hc : (Fintype.card I : ℂ) = 0 := by rw [← sq_mul_sq (I := I), h, zero_mul]
    have : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff]; exact_mod_cast hc
    exact (IsEmpty.false i.1).elim
  · field_simp
lemma traceSystem_add (x y : Op (I × I)) : traceSystem (x + y) = traceSystem x + traceSystem y := by
  ext i j; simp [traceSystem, Finset.sum_add_distrib]
lemma traceSystem_sum {α : Type} (s : Finset α) (f : α → Op (I × I)) :
    traceSystem (∑ a ∈ s, f a) = ∑ a ∈ s, traceSystem (f a) := by
  ext i j; simp [traceSystem, Matrix.sum_apply]; rw [Finset.sum_comm]
lemma card_smul_traceSystem_outer_ket (l : Op I) :
    (Fintype.card I : ℂ) • (traceSystem (outer (ket l) (ket l)))ᵀ = lᴴ * l := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.transpose_apply, traceSystem, outer, ket_apply,
    star_div₀, star_sq, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rw [← sq_mul_sq (I := I)]
  by_cases h : sq I = 0
  · have hc : (Fintype.card I : ℂ) = 0 := by rw [← sq_mul_sq (I := I), h, zero_mul]
    have : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff]; exact_mod_cast hc
    exact (IsEmpty.false i).elim
  · rw [Finset.mul_sum]; congr 1; ext a; field_simp
theorem canonicalC_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalC (generator r) = representationC r := by
  have hc := fun a => Pi_choi_conj (r.jump a) (r.traceless a)
  unfold canonicalC generator hamiltonianGenerator representationD representationC
  rw [choi_add, choi_smul, choi_sub, choi_sub, choi_sum, choi_smul, choi_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Pi_choi_leftRight_one, Pi_choi_one_leftRight,
    hc, sub_zero, smul_zero, add_zero, zero_add]
theorem card_qubits (n : ℕ) : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by
  simp [Qubits]
theorem canonicalA_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalA (generator r) = representationA r := by
  unfold canonicalA
  rw [canonicalC_generator, representationC, traceSystem_sum, Matrix.transpose_sum,
    Finset.smul_sum, representationA]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← card_qubits n, card_smul_traceSystem_outer_ket]
theorem canonicalD_generator {n : ℕ} (r : LindbladRepresentation n) :
    canonicalD (generator r) = representationD r := by
  unfold canonicalD
  rw [canonicalA_generator, canonicalC_generator, representationC, inverseChoi_sum, representationD]
  simp only [inverseChoi_outer_ket]
end LindbladTolerant.Testing.M23
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
def dot (v w : I × I → ℂ) : ℂ := ∑ k, star (v k) * w k
lemma outer_mul_outer (a b c e : I × I → ℂ) :
    outer a b * outer c e = dot b c • outer a e := by
  ext i j
  simp only [Matrix.mul_apply, outer, dot, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma trace_outer (a b : I × I → ℂ) : (outer a b).trace = dot b a := by
  simp only [Matrix.trace, Matrix.diag, outer, dot]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma conjTranspose_outer (a b : I × I → ℂ) : (outer a b)ᴴ = outer b a := by
  ext i j; simp [outer, Matrix.conjTranspose_apply, mul_comm]
lemma mul_outer (M : Op (I × I)) (a b : I × I → ℂ) : M * outer a b = outer (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma outer_mul (M : Op (I × I)) (a b : I × I → ℂ) : outer a b * M = outer a (Mᴴ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma dot_comm_star (a b : I × I → ℂ) : dot a b = star (dot b a) := by
  simp only [dot, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring
lemma sum_normSq_eq (X : Op (I × I)) :
    ∑ i, ∑ j, Complex.normSq (X i j) = (Xᴴ * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]
lemma choi_inverseChoi [Nonempty I] (c : Op (I × I)) : choi (inverseChoi c) = c := by
  ext i j
  simp only [choi, inverseChoi]
  have := card_ne_zero' (I := I)
  field_simp
lemma frobenius_sq_choi [Nonempty I] (g : Super I I) :
    (∑ ij, ∑ rs, Complex.normSq (g ij rs)) / (Fintype.card I : ℝ)^2 =
      ∑ p, ∑ q, Complex.normSq (choi g p q) := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  simp only [choi, Complex.normSq_div, Complex.normSq_natCast]
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  have e : ∀ x : ℝ, x / (Fintype.card I : ℝ)^2 = x / ((Fintype.card I : ℝ) * (Fintype.card I : ℝ)) :=
    fun x => by ring
  simp only [e]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
end LindbladTolerant.Testing.M23
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
namespace LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
variable {I : Type} [Fintype I] [DecidableEq I]
lemma dot_phi_phi [Nonempty I] : dot (phi : I × I → ℂ) phi = 1 := phi_norm
lemma C_mul_outer_phi [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (w : I × I → ℂ) :
    C * outer phi w = 0 := by
  rw [← hP, Matrix.mul_assoc, Pi_mul_outer_phi, Matrix.mul_zero]
lemma outer_phi_mul_C [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (v : I × I → ℂ) :
    outer v phi * C = 0 := by
  rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, outer_phi_mul_Pi, Matrix.zero_mul,
    Matrix.zero_mul]
lemma trace_X_sq [Nonempty I] (C : Op (I × I))
    (hP : orthogonalProjector * C * orthogonalProjector = C) (u : I × I → ℂ) :
    ((C - (1/2 : ℂ) • (outer u phi + outer phi u)) *
      (C - (1/2 : ℂ) • (outer u phi + outer phi u))).trace =
      (C * C).trace + (1/4 : ℂ) * (dot phi u * dot phi u + dot u phi * dot u phi
        + 2 * dot u u) := by
  have e1 := C_mul_outer_phi C hP u
  have e2 := outer_phi_mul_C C hP u
  have t1 : (C * outer u phi).trace = 0 := by
    rw [Matrix.trace_mul_comm, e2, Matrix.trace_zero]
  have t2 : (outer phi u * C).trace = 0 := by
    rw [Matrix.trace_mul_comm, e1, Matrix.trace_zero]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, e1, e2, outer_mul_outer, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, t1, t2, trace_outer, Matrix.trace_zero, smul_zero, smul_eq_mul,
    dot_phi_phi, add_zero, zero_add, smul_add]
  ring
lemma dot_phi_ket [Nonempty I] (A : Op I) :
    dot (phi : I × I → ℂ) (ket A) = A.trace / (Fintype.card I : ℂ) := by
  simp only [dot, phi_apply, ket_apply, star_div₀, star_sq]
  rw [Fintype.sum_prod_type]
  have : ∀ a : I, ∑ b : I, star (if a = b then (1:ℂ) else 0) / sq I * (A a b / sq I)
      = A a a / (sq I * sq I) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.sum_div, sq_mul_sq]
  rfl
lemma dot_ket_ket [Nonempty I] (A : Op I) :
    dot (ket A) (ket A) * (Fintype.card I : ℂ) = (Aᴴ * A).trace := by
  simp only [dot, ket_apply, star_div₀, star_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul, ← sq_mul_sq (I := I)]
  have hs := sq_ne_zero (I := I)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp
lemma trace_traceSystem (x : Op (I × I)) : (traceSystem x).trace = x.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
lemma traceSystem_smul (c : ℂ) (x : Op (I × I)) : traceSystem (c • x) = c • traceSystem x := by
  ext i j; simp [traceSystem, Finset.mul_sum]
lemma trace_real_of_herm {J : Type} [Fintype J] (X : Op J) (h : Xᴴ = X) :
    X.trace = ((X.trace.re : ℝ) : ℂ) := by
  have h2 : star X.trace = X.trace := by rw [← Matrix.trace_conjTranspose, h]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h2
    simp at this
    linarith
theorem rsi_main {n : ℕ} (g : Super (Qubits n) (Qubits n)) (hl : IsLindblad g)
    (hp : 0 < rate g) :
    frobenius (canonicalD g) = rate g * Real.sqrt (1 + functional (jumpState g hp)) := by
  obtain ⟨r, rfl⟩ := hl
  have hne : Nonempty (Qubits n) := ⟨fun _ => false⟩
  set C := canonicalC (generator r) with hCdef
  set A := canonicalA (generator r) with hAdef
  set T := traceSystem C with hTdef
  have hP : orthogonalProjector * C * orthogonalProjector = C := by
    rw [hCdef, canonicalC]
    rw [Matrix.mul_assoc orthogonalProjector (choi (generator r)) orthogonalProjector]
    have hPP : (orthogonalProjector : Op (Qubits n × Qubits n)) * orthogonalProjector =
        orthogonalProjector := by
      rw [orthogonalProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul, phiProjector, outer_mul_outer, dot_phi_phi, one_smul]
      abel
    simp only [← Matrix.mul_assoc, hPP]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPP, ← Matrix.mul_assoc]
  have hCh : Cᴴ = C := by
    rw [hCdef, canonicalC_generator, representationC, Matrix.conjTranspose_sum]
    simp only [conjTranspose_outer]
  have hAh : Aᴴ = A := by
    rw [hAdef, canonicalA_generator, representationA, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcard : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := card_qubits n
  have hcardR : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast (card_qubits n)
  have hA : A = (Fintype.card (Qubits n) : ℂ) • Tᵀ := by
    rw [hAdef, canonicalA, hcard]
  have hX : choi (canonicalD (generator r)) =
      C - (1/2 : ℂ) • (outer (ket A) phi + outer phi (ket A)) := by
    rw [canonicalD, choi_sub, choi_smul, choi_add, choi_inverseChoi, choi_leftRight_one,
      choi_one_leftRight, ← hAdef, hAh]
  set u := ket A with hu
  set Γ := rate (generator r) with hΓ
  have hTrC : C.trace = (Γ : ℂ) := by
    rw [hΓ, rate, ← hCdef]; exact trace_real_of_herm C hCh
  have hdpu : dot phi u = (Γ : ℂ) := by
    rw [hu, dot_phi_ket, hA, Matrix.trace_smul, Matrix.trace_transpose, hTdef,
      trace_traceSystem, hTrC, smul_eq_mul]
    field_simp [card_ne_zero' (I := Qubits n)]
  have hdup : dot u phi = (Γ : ℂ) := by
    rw [dot_comm_star, hdpu, Complex.star_def, Complex.conj_ofReal]
  have hduu : dot u u = (Fintype.card (Qubits n) : ℂ) * (T * T).trace := by
    have h1 := dot_ket_ket A
    rw [← hu, hAh, hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      ← Matrix.transpose_mul, Matrix.trace_transpose, smul_eq_mul, smul_eq_mul] at h1
    have hc := card_ne_zero' (I := Qubits n)
    field_simp at h1
    linear_combination h1
  have hXh : (C - (1/2 : ℂ) • (outer u phi + outer phi u))ᴴ =
      C - (1/2 : ℂ) • (outer u phi + outer phi u) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      conjTranspose_outer, conjTranspose_outer, hCh]
    simp only [star_div₀, star_one, star_ofNat]
    rw [add_comm (outer phi u)]
  have hF2 : (∑ ij, ∑ rs, Complex.normSq (canonicalD (generator r) ij rs)) /
      (Fintype.card (Qubits n) : ℝ)^2 =
      (C * C).trace.re + (Γ^2 + Γ^2 + 2 * ((Fintype.card (Qubits n) : ℝ) * (T*T).trace.re)) / 4 := by
    rw [frobenius_sq_choi, hX, sum_normSq_eq, hXh, trace_X_sq C hP u, hdpu, hdup, hduu]
    simp only [Complex.add_re, Complex.mul_re]
    have h2 : ((2:ℂ)^n) = (((2:ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
    norm_num
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hTT : ((T * T).trace.re) = ((T * T).trace.re) := rfl
  have hfun : functional (jumpState (generator r) hp) =
      (Γ⁻¹)^2 * (C * C).trace.re +
        ((2:ℝ)^n * ((Γ⁻¹)^2 * (T * T).trace.re) - 1) / 2 := by
    rw [functional, jumpState, ← hCdef, traceSystem_smul, ← hTdef, ← hΓ]
    have hc : ((Γ : ℂ))⁻¹ = ((Γ⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hΓpos : 0 < Γ := hp
  have key : (∑ ij, ∑ rs, Complex.normSq (canonicalD (generator r) ij rs)) /
      (Fintype.card (Qubits n) : ℝ)^2 =
      Γ^2 * (1 + functional (jumpState (generator r) hp)) := by
    rw [hF2, hfun, hcardR]
    field_simp
    ring
  rw [frobenius, key, Real.sqrt_mul (sq_nonneg Γ), Real.sqrt_sq hΓpos.le]
end LindbladTolerant.Testing.M23
open LindbladTolerant.Testing
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (g : Super (Qubits n) (Qubits n)) (hl : IsLindblad g) (hp : 0 < rate g) :
    frobenius (canonicalD g) = rate g * Real.sqrt (1 + functional (jumpState g hp)) :=
  LindbladTolerant.Testing.M23.rsi_main g hl hp
