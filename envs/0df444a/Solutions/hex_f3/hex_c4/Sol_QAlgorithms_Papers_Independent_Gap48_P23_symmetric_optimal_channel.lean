-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P23.symmetric_optimal_channel
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:16:50.024479+00:00
-- url     : https://prove2.me/submissions/a3f0e55f-9034-448b-a869-83ed76d78bf5

import Definitions.hex_b9.hex_22.Def_QAlgorithms_Papers_Independent_Gap48_P23

open QAlgorithms QAlgorithms.Papers.Independent.Gap48.P23
open QAlgorithms.Papers.Independent.Information100.P58 (Word)
open QAlgorithms.Papers.Independent.Information100.P63 (tensorPower)
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open Matrix Set

noncomputable section

set_option linter.unusedSectionVars false

namespace SymmetricOptimalChannel

variable {I O K : Type*} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O]

/-- Positive Choi matrices with identity partial trace over the output. -/
private def choiSet (I O : Type*) [Fintype O] [DecidableEq I] : Set (Matrix (O × I) (O × I) ℂ) :=
  {J | J.PosSemidef ∧ traceLeft J = 1}

private def vectorizedKraus (E : K → Matrix O I ℂ) : Matrix (O × I) K ℂ :=
  of fun p k => E k p.1 p.2

private def gram (E : K → Matrix O I ℂ) : Matrix (O × I) (O × I) ℂ :=
  vectorizedKraus E * (vectorizedKraus E)ᴴ

private theorem gram_apply (E : K → Matrix O I ℂ) (a b : O) (i j : I) :
    gram E (a, i) (b, j) = ∑ k, E k a i * conj (E k b j) := by
  simp [gram, vectorizedKraus, mul_apply, conjTranspose_apply, RCLike.star_def]

private theorem traceLeft_gram (E : K → Matrix O I ℂ) :
    traceLeft (gram E) = (∑ k, (E k)ᴴ * E k)ᵀ := by
  ext i j
  simp only [traceLeft, of_apply, gram_apply, transpose_apply, Matrix.sum_apply, mul_apply,
    conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem ofChoi_gram (E : K → Matrix O I ℂ) : ofChoi (gram E) = krausApply E := by
  funext ρ
  ext a b
  simp only [ofChoi, gram_apply, krausApply, Matrix.sum_apply, mul_apply, conjTranspose_apply,
    Finset.sum_mul, RCLike.star_def]
  calc
    _ = ∑ j, ∑ k, ∑ i, E k a i * ρ i j * conj (E k b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := Finset.sum_comm

private theorem gram_factor {J : Matrix (O × I) (O × I) ℂ} (hJ : J.PosSemidef) :
    ∃ E : O × I → Matrix O I ℂ, gram E = J := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  refine ⟨fun k => of fun a i => Bᴴ (a, i) k, ?_⟩
  have he : vectorizedKraus (fun k => of fun a i => Bᴴ (a, i) k) = Bᴴ := rfl
  rw [gram, he, conjTranspose_conjTranspose, ← star_eq_conjTranspose, ← hB]

private theorem channel_of_choi {J : Matrix (O × I) (O × I) ℂ} (hJ : J ∈ choiSet I O) :
    IsChannel (ofChoi J) := by
  obtain ⟨E, rfl⟩ := gram_factor hJ.1
  let e : (O × I) ≃ Fin (Fintype.card (O × I)) := Fintype.equivFin _
  refine ⟨_, E ∘ e.symm, ?_, ?_⟩
  · have hn := congrArg transpose hJ.2
    rw [traceLeft_gram, transpose_transpose, transpose_one] at hn
    change ∑ k, (E (e.symm k))ᴴ * E (e.symm k) = 1
    rwa [e.symm.sum_comp (fun k => (E k)ᴴ * E k)]
  · intro ρ
    rw [ofChoi_gram]
    exact (e.symm.sum_comp (fun k => E k * ρ * (E k)ᴴ)).symm

private theorem choi_of_channel {Φ : Superop I O} (hΦ : IsChannel Φ) :
    ∃ J ∈ choiSet I O, ofChoi J = Φ := by
  obtain ⟨m, E, hE, hΦ⟩ := hΦ
  refine ⟨gram E, ⟨posSemidef_self_mul_conjTranspose _, ?_⟩, ?_⟩
  · rw [traceLeft_gram, show ∑ k, (E k)ᴴ * E k = 1 from hE, transpose_one]
  · rw [ofChoi_gram]
    exact (funext hΦ).symm

/-- The squared Hilbert–Schmidt norm, written entrywise for the midpoint identity. -/
private def energy {A : Type*} [Fintype A] (J : Matrix A A ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (J i j)

private theorem energy_trace {A : Type*} [Fintype A] (J : Matrix A A ℂ) :
    energy J = (Jᴴ * J).trace.re := by
  simp only [energy, trace, diag, mul_apply, conjTranspose_apply, RCLike.star_def,
    Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Finset.sum_comm

private theorem energy_entry_le {A : Type*} [Fintype A] (J : Matrix A A ℂ) (i j : A) :
    Complex.normSq (J i j) ≤ energy J := by
  classical
  unfold energy
  exact (Finset.single_le_sum (f := fun k => Complex.normSq (J i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, Complex.normSq (J k l))
      (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

private theorem energy_pos {A : Type*} [Fintype A] {J : Matrix A A ℂ} (h : J ≠ 0) :
    0 < energy J := by
  obtain ⟨i, j, hij⟩ : ∃ i j, J i j ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext fun i j => hh i j)
  exact (Complex.normSq_pos.mpr hij).trans_le (energy_entry_le J i j)

private theorem closed_choiSet : IsClosed (choiSet I O) := by
  have ht : Continuous (traceLeft (α := O) (β := I)) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetSum _ fun a _ => continuous_id.matrix_elem (a, i) (a, j)
  have hp : IsClosed {J : Matrix (O × I) (O × I) ℂ | J.PosSemidef} := by
    simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, ofPred_and, ofPred_forall]
    refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
      (isClosed_iInter fun v => ?_)
    have hc : Continuous (fun J : Matrix (O × I) (O × I) ℂ => star v ⬝ᵥ (J *ᵥ v)) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact isClosed_le continuous_const hc
  exact hp.inter (isClosed_eq ht continuous_const)

private theorem compact_choiSet : IsCompact (choiSet I O) := by
  let N : ℝ := Fintype.card I
  refine (isCompact_closedBall (0 : Matrix (O × I) (O × I) ℂ)
    (Fintype.card (O × I) * N)).of_isClosed_subset closed_choiSet ?_
  intro J hJ
  have ht : J.trace = (Fintype.card I : ℂ) := by
    have hh := congrArg Matrix.trace hJ.2
    rw [trace_one, Matrix.trace] at hh
    change (∑ i, ∑ a, J (a, i) (a, i)) = _ at hh
    rwa [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.1.nonneg
  rw [star_eq_conjTranspose] at hB
  have hE : energy B = N := by rw [energy_trace, ← hB, ht, Complex.natCast_re]
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hb (i j : O × I) : ‖B i j‖ ≤ Real.sqrt N := by
    have hh := energy_entry_le B i j
    rw [hE, Complex.normSq_eq_norm_sq] at hh
    exact (Real.le_sqrt (norm_nonneg _) hN).2 hh
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (by positivity), hB]
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : O × I, N := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, conjTranspose_apply, RCLike.star_def, Complex.norm_conj, ← Real.mul_self_sqrt hN]
      exact mul_le_mul (hb k i) (hb k j) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp

private theorem nonempty_choiSet (a : O) : (choiSet I O).Nonempty := by
  classical
  let J : Matrix (O × I) (O × I) ℂ := diagonal fun p => if p.1 = a then 1 else 0
  refine ⟨J, posSemidef_diagonal_iff.mpr (fun p => by split <;> simp), ?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simp [traceLeft, J]
  · simp [traceLeft, J, Matrix.diagonal_apply, h, one_apply]

private def midpoint {A : Type*} (J L : Matrix A A ℂ) : Matrix A A ℂ :=
  (1 / 2 : ℝ) • (J + L)

private theorem midpoint_choi {J L : Matrix (O × I) (O × I) ℂ}
    (hJ : J ∈ choiSet I O) (hL : L ∈ choiSet I O) : midpoint J L ∈ choiSet I O := by
  refine ⟨(hJ.1.add hL.1).smul (by norm_num), ?_⟩
  have hleft (A : Matrix (O × I) (O × I) ℂ) (i j : I) :
      traceLeft A i j = ∑ a, A (a, i) (a, j) := rfl
  ext i j
  calc
    traceLeft (midpoint J L) i j = (1 / 2 : ℝ) • (traceLeft J i j + traceLeft L i j) := by
      simp only [hleft, midpoint, Matrix.smul_apply, Matrix.add_apply, ← Finset.smul_sum,
        Finset.sum_add_distrib]
    _ = _ := by
      rw [hJ.2, hL.2, ← two_smul ℝ, smul_smul]
      norm_num

private theorem energy_midpoint {A : Type*} [Fintype A] (J L : Matrix A A ℂ) :
    4 * energy (midpoint J L) = 2 * energy J + 2 * energy L - energy (J - L) := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [midpoint, Complex.normSq_apply]
  ring

private theorem continuous_energy {A : Type*} [Fintype A] :
    Continuous (energy (A := A)) := by
  unfold energy
  simp_rw [Complex.normSq_eq_norm_sq]
  fun_prop

private theorem conj_comp {A : Type*} [Fintype A] (V W X : Matrix A A ℂ) :
    conjSuperop V (conjSuperop W X) = conjSuperop (V * W) X := by
  simp [conjSuperop, conjTranspose_mul, Matrix.mul_assoc]

private theorem unitary_left {A : Type*} [Fintype A] [DecidableEq A]
    {V : Matrix A A ℂ} (hV : V ∈ unitaryGroup A ℂ) : Vᴴ * V = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hV

private theorem unitary_right {A : Type*} [Fintype A] [DecidableEq A]
    {V : Matrix A A ℂ} (hV : V ∈ unitaryGroup A ℂ) : V * Vᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hV

private theorem adjoint_unitary {A : Type*} [Fintype A] [DecidableEq A]
    {V : Matrix A A ℂ} (hV : V ∈ unitaryGroup A ℂ) : Vᴴ ∈ unitaryGroup A ℂ := by
  exact Matrix.mem_unitaryGroup_iff.mpr (by simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using unitary_left hV)

private theorem vec_twist (E : K → Matrix O I ℂ) (V : Matrix I I ℂ) (W : Matrix O O ℂ) :
    vectorizedKraus (fun k => W * E k * V) = kronecker W Vᵀ * vectorizedKraus E := by
  ext ⟨a, i⟩ k
  simp only [vectorizedKraus, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
    change W a b * E k b j * V j i = (W a b * V j i) * E k b j
    ring

/-- The Choi action of input conjugation by `V` and output conjugation by `W`. -/
private def twist (V : Matrix I I ℂ) (W : Matrix O O ℂ) :
    Matrix (O × I) (O × I) ℂ → Matrix (O × I) (O × I) ℂ :=
  conjSuperop (kronecker W Vᵀ)

private theorem twist_gram (E : K → Matrix O I ℂ) (V : Matrix I I ℂ) (W : Matrix O O ℂ) :
    twist V W (gram E) = gram (fun k => W * E k * V) := by
  unfold twist conjSuperop gram
  rw [vec_twist, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem ofChoi_twist {J : Matrix (O × I) (O × I) ℂ} (hJ : J.PosSemidef)
    (V : Matrix I I ℂ) (W : Matrix O O ℂ) (ρ : Matrix I I ℂ) :
    ofChoi (twist V W J) ρ = conjSuperop W (ofChoi J (conjSuperop V ρ)) := by
  obtain ⟨E, rfl⟩ := gram_factor hJ
  rw [twist_gram, ofChoi_gram, ofChoi_gram]
  simp only [krausApply, conjSuperop, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem twist_choi {J : Matrix (O × I) (O × I) ℂ} (hJ : J ∈ choiSet I O)
    {V : Matrix I I ℂ} {W : Matrix O O ℂ}
    (hV : V ∈ unitaryGroup I ℂ) (hW : W ∈ unitaryGroup O ℂ) : twist V W J ∈ choiSet I O := by
  obtain ⟨E, rfl⟩ := gram_factor hJ.1
  have hn : ∑ k, (E k)ᴴ * E k = 1 := by
    simpa [traceLeft_gram] using congrArg transpose hJ.2
  rw [twist_gram]
  refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
  have hterm (k : O × I) : (W * E k * V)ᴴ * (W * E k * V) = Vᴴ * ((E k)ᴴ * E k) * V := by
    simp only [conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Vᴴ * (E k)ᴴ) Wᴴ W, unitary_left hW, Matrix.mul_one]
  rw [traceLeft_gram]
  simp only [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hn, Matrix.mul_one, unitary_left hV, transpose_one]

private theorem energy_twist (J : Matrix (O × I) (O × I) ℂ)
    {V : Matrix I I ℂ} {W : Matrix O O ℂ}
    (hV : V ∈ unitaryGroup I ℂ) (hW : W ∈ unitaryGroup O ℂ) :
    energy (twist V W J) = energy J := by
  let B := kronecker W Vᵀ
  have hB : Bᴴ * B = 1 := by
    dsimp [B]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, unitary_left hW,
      unitary_left (transpose_mem_unitaryGroup_iff.mpr hV), one_kronecker_one]
  rw [energy_trace, energy_trace]
  change ((B * J * Bᴴ)ᴴ * (B * J * Bᴴ)).trace.re = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul,
    ← Matrix.mul_assoc Jᴴ J, ← Matrix.mul_assoc B (Jᴴ * J), trace_mul_cycle,
    hB, Matrix.one_mul]

private theorem tensor_mul (n : ℕ) {d : ℕ} (V U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPower n (V * U) = tensorPower n V * tensorPower n U := by
  ext x y
  change (∏ i, (V * U) (x i) (y i)) = _
  simp only [mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

private theorem tensor_adjoint (n : ℕ) {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPower n Uᴴ = (tensorPower n U)ᴴ := by
  ext x y
  change (∏ i, star (U (y i) (x i))) = star (∏ i, U (y i) (x i))
  exact (map_prod (starRingEnd ℂ) _ _).symm

private theorem tensor_one (n d : ℕ) :
    tensorPower n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  classical
  ext x y
  change (∏ i, (1 : Matrix (Fin d) (Fin d) ℂ) (x i) (y i)) = _
  by_cases h : x = y
  · subst y
    simp
  · rw [one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)

private theorem tensor_unitary (n : ℕ) {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) : tensorPower n U ∈ unitaryGroup (Word n d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, ← tensor_adjoint, ← tensor_mul, unitary_right hU, tensor_one]

private theorem conj_permutation {A : Type*} [Fintype A] [DecidableEq A]
    (e : Equiv.Perm A) (X : Matrix A A ℂ) (i j : A) :
    conjSuperop (QAlgorithms.Papers.Independent.Information100.P34.permutationMatrix e) X i j =
      X (e.symm i) (e.symm j) := by
  simp only [conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
    QAlgorithms.Papers.Independent.Information100.P34.permutationMatrix, apply_ite, star_one, star_zero,
    ← e.symm_apply_eq, ite_mul, one_mul, zero_mul, mul_one, mul_zero]
  simp

private theorem word_permutation_unitary {n d : ℕ} (p : Equiv.Perm (Fin n)) :
    wordPermutationMatrix n d p ∈ unitaryGroup (Word n d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose]
  have hh : wordPermutationMatrix n d p * (wordPermutationMatrix n d p)ᴴ =
      conjSuperop (wordPermutationMatrix n d p) 1 := by simp [conjSuperop]
  rw [hh]
  ext i j
  rw [wordPermutationMatrix, conj_permutation]
  simp [one_apply]

private theorem conj_single {A : Type*} [Fintype A] [DecidableEq A]
    (V : Matrix A A ℂ) (x i j : A) :
    conjSuperop V (single x x 1) i j = V i x * conj (V j x) := by
  classical
  rw [conjSuperop, Matrix.mul_apply]
  have hh (k : A) : (V * (single x x 1 : Matrix A A ℂ)) i k = if k = x then V i x else 0 := by
    split
    next h => subst k; simp [Matrix.mul_single_apply_same]
    next h => exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _
  simp [hh, ite_mul, Matrix.conjTranspose_apply, RCLike.star_def]

private theorem permute_encoded {n d : ℕ} (p : Equiv.Perm (Fin n))
    (U : Matrix (Fin d) (Fin d) ℂ) (x : Word n d) :
    conjSuperop (wordPermutationMatrix n d p) (encodedInput U x) = encodedInput U (permuteWord p x) := by
  ext i j
  rw [wordPermutationMatrix, conj_permutation, encodedInput, encodedInput, conj_single, conj_single]
  have hentry (y : Word n d) :
      tensorPower n U (permuteWord p.symm y) x = tensorPower n U y (permuteWord p x) := by
    change (∏ k, U (y (p k)) (x k)) = ∏ k, U (y k) (x (p.symm k))
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp p (fun k => U (y k) (x (p.symm k)))
  rw [show (Equiv.arrowCongr p (Equiv.refl (Fin d))).symm i = permuteWord p.symm i from rfl,
    show (Equiv.arrowCongr p (Equiv.refl (Fin d))).symm j = permuteWord p.symm j from rfl,
    hentry, hentry]

section Optimization

variable {n d : ℕ}

private abbrev Choi (n d : ℕ) := Matrix (Fin d × Word n d) (Fin d × Word n d) ℂ
private abbrev Test (n d : ℕ) := Word n d × unitaryGroup (Fin d) ℂ

private def testFidelity (f : Word n d → Fin d) (J : Choi n d) (z : Test n d) : ℝ :=
  inputFidelity f (ofChoi J) z.1 z.2

private def score (f : Word n d → Fin d) (J : Choi n d) : ℝ :=
  ⨅ z : Test n d, testFidelity f J z

private theorem continuous_ofChoi {X : Type*} [TopologicalSpace X]
    {J : X → Matrix (O × I) (O × I) ℂ} {ρ : X → Matrix I I ℂ}
    (hJ : Continuous J) (hρ : Continuous ρ) : Continuous (fun t => ofChoi (J t) (ρ t)) := by
  apply continuous_matrix
  intro a b
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hJ.matrix_elem (a, i) (b, j)).mul (hρ.matrix_elem i j)

private theorem continuous_test_left (f : Word n d → Fin d) (z : Test n d) :
    Continuous (fun J : Choi n d => testFidelity f J z) := by
  exact Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_ofChoi continuous_id continuous_const)).matrix_trace)

private theorem continuous_test_unitary (f : Word n d → Fin d) (J : Choi n d) (x : Word n d) :
    Continuous (fun U : unitaryGroup (Fin d) ℂ => testFidelity f J (x, U)) := by
  have hu : Continuous (fun U : unitaryGroup (Fin d) ℂ => U.val) := continuous_subtype_val
  have hT : Continuous (fun U : unitaryGroup (Fin d) ℂ => tensorPower n U.val) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetProd _ fun k _ => hu.matrix_elem (i k) (j k)
  have henc : Continuous (fun U : unitaryGroup (Fin d) ℂ => encodedInput U.val x) :=
    (hT.matrix_mul continuous_const).matrix_mul hT.matrix_conjTranspose
  have hout : Continuous (fun U : unitaryGroup (Fin d) ℂ => targetDensity U.val (f x)) :=
    (hu.matrix_mul continuous_const).matrix_mul hu.matrix_conjTranspose
  exact Complex.continuous_re.comp ((hout.matrix_mul (continuous_ofChoi continuous_const henc)).matrix_trace)

private theorem range_test_eq (f : Word n d → Fin d) (J : Choi n d) :
    Set.range (testFidelity f J) = fidelityValues (fun _ => True) f (ofChoi J) := by
  ext t
  change (∃ z : Test n d, testFidelity f J z = t) ↔
    ∃ x, True ∧ ∃ U : unitaryGroup (Fin d) ℂ, t = inputFidelity f (ofChoi J) x U
  constructor
  · rintro ⟨⟨x, U⟩, h⟩
    exact ⟨x, trivial, U, h.symm⟩
  · rintro ⟨x, -, U, h⟩
    exact ⟨(x, U), h.symm⟩

private theorem score_eq (f : Word n d → Fin d) (J : Choi n d) :
    score f J = functionFidelity (fun _ => True) f (ofChoi J) := by
  unfold score iInf functionFidelity
  rw [range_test_eq]

private theorem bdd_test (f : Word n d → Fin d) (J : Choi n d) :
    BddBelow (Set.range (testFidelity f J)) := by
  rw [show Set.range (testFidelity f J) = ⋃ x, Set.range (fun U => testFidelity f J (x, U)) by
    ext t
    simp only [mem_range, mem_iUnion, Prod.exists]]
  exact (isCompact_iUnion fun x => isCompact_range (continuous_test_unitary f J x)).bddBelow

private theorem le_score_iff [Nonempty (Word n d)]
    (f : Word n d → Fin d) (J : Choi n d) (t : ℝ) :
    t ≤ score f J ↔ ∀ z, t ≤ testFidelity f J z := by
  constructor
  · intro h z
    exact h.trans (ciInf_le (bdd_test f J) z)
  · intro h
    exact le_ciInf h

private theorem test_midpoint (f : Word n d → Fin d) (J L : Choi n d) (z : Test n d) :
    testFidelity f (midpoint J L) z = (testFidelity f J z + testFidelity f L z) / 2 := by
  have hmid (ρ : Matrix (Word n d) (Word n d) ℂ) :
      ofChoi (midpoint J L) ρ = midpoint (ofChoi J ρ) (ofChoi L ρ) := by
    ext a b
    simp only [ofChoi, midpoint, Matrix.smul_apply, Matrix.add_apply, smul_mul_assoc,
      add_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [testFidelity, inputFidelity, hmid]
  simp only [effectProb, midpoint, Matrix.mul_smul,
    Matrix.mul_add, trace_smul, trace_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  ring

private theorem fidelity_twist_permutation (f : Word n d → Fin d) (hf : WordSymmetric f)
    {J : Choi n d} (hJ : J.PosSemidef) (p : Equiv.Perm (Fin n)) (x : Word n d)
    (U : unitaryGroup (Fin d) ℂ) :
    testFidelity f (twist (wordPermutationMatrix n d p) 1 J) (x, U) =
      testFidelity f J (permuteWord p x, U) := by
  unfold testFidelity inputFidelity
  dsimp only
  rw [ofChoi_twist hJ, permute_encoded, hf p x]
  simp [conjSuperop]

private theorem fidelity_twist_unitary (f : Word n d → Fin d) {J : Choi n d} (hJ : J.PosSemidef)
    (V U : unitaryGroup (Fin d) ℂ) (x : Word n d) :
    testFidelity f (twist (tensorPower n V.val) V.valᴴ J) (x, U) =
      testFidelity f J (x, V * U) := by
  unfold testFidelity inputFidelity
  dsimp only
  rw [ofChoi_twist hJ]
  have hin : conjSuperop (tensorPower n V.val) (encodedInput U.val x) = encodedInput (V * U).val x := by
    unfold encodedInput
    rw [conj_comp, ← tensor_mul]
    rfl
  rw [hin]
  unfold effectProb targetDensity conjSuperop
  rw [show (V * U).val = V.val * U.val from rfl, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc (_ * _ * _) (_ * _) V.val, trace_mul_comm _ V.val]
  simp only [Matrix.mul_assoc]

private def optimalChoiSet (f : Word n d → Fin d) (t : ℝ) : Set (Choi n d) :=
  choiSet (Word n d) (Fin d) ∩ {J | ∀ z, t ≤ testFidelity f J z}

private theorem compact_optimalChoiSet (f : Word n d → Fin d) (t : ℝ) :
    IsCompact (optimalChoiSet f t) := by
  apply compact_choiSet.inter_right
  rw [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_test_left f z)

private theorem midpoint_optimal {f : Word n d → Fin d} {t : ℝ} {J L : Choi n d}
    (hJ : J ∈ optimalChoiSet f t) (hL : L ∈ optimalChoiSet f t) :
    midpoint J L ∈ optimalChoiSet f t := by
  refine ⟨midpoint_choi hJ.1 hL.1, fun z => ?_⟩
  rw [test_midpoint]
  linarith [hJ.2 z, hL.2 z]

private theorem eq_of_minimum_energy {f : Word n d → Fin d} {t : ℝ} {J L : Choi n d}
    (hJ : J ∈ optimalChoiSet f t) (hmin : IsMinOn energy (optimalChoiSet f t) J)
    (hL : L ∈ optimalChoiSet f t) (he : energy L = energy J) : L = J := by
  by_contra hne
  have hp := energy_pos (sub_ne_zero.mpr (Ne.symm hne))
  have hm : energy J ≤ energy (midpoint J L) := hmin (midpoint_optimal hJ hL)
  linarith [energy_midpoint J L]

private theorem exists_symmetric_optimum (f : Word n d → Fin d) (hf : WordSymmetric f)
    (a : Fin d) :
    ∃ Φ : Superop (Word n d) (Fin d), IsFunctionOptimal (fun _ => True) f Φ ∧
      PermutationInvariant Φ ∧ WordUnitaryEquivariant Φ := by
  let : Nonempty (Word n d) := ⟨fun _ => a⟩
  have husc : UpperSemicontinuous (score f) :=
    upperSemicontinuous_ciInf (bdd_test f) fun z => (continuous_test_left f z).upperSemicontinuous
  obtain ⟨J₀, hJ₀, hmax⟩ := (husc.upperSemicontinuousOn _).exists_isMaxOn
    (nonempty_choiSet a) compact_choiSet
  let t := score f J₀
  have hJ₀' : J₀ ∈ optimalChoiSet f t := ⟨hJ₀, (le_score_iff f J₀ t).mp le_rfl⟩
  -- Pick the unique minimum-energy matrix among all optimizers.
  obtain ⟨J, hJ, hmin⟩ := (compact_optimalChoiSet f t).exists_isMinOn
    ⟨J₀, hJ₀'⟩ continuous_energy.continuousOn
  have hScore : score f J = t := le_antisymm (hmax hJ.1) ((le_score_iff f J t).mpr hJ.2)
  refine ⟨ofChoi J, ⟨channel_of_choi hJ.1, ?_⟩, ?_, ?_⟩
  · rw [← score_eq, hScore]
    symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨ofChoi J₀, channel_of_choi hJ₀, score_eq f J₀⟩, ?_⟩
    rintro r ⟨Φ, hΦ, rfl⟩
    obtain ⟨L, hL, rfl⟩ := choi_of_channel hΦ
    rw [← score_eq]
    exact hmax hL
  · intro p ρ
    have hv := word_permutation_unitary (d := d) p
    have hw : (1 : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Fin d) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by simp)
    have hL : twist (wordPermutationMatrix n d p) 1 J ∈ optimalChoiSet f t := by
      refine ⟨twist_choi hJ.1 hv hw, ?_⟩
      rintro ⟨x, U⟩
      rw [fidelity_twist_permutation f hf hJ.1.1]
      exact hJ.2 (permuteWord p x, U)
    have heq := eq_of_minimum_energy hJ hmin hL (energy_twist J hv hw)
    have hρ := ofChoi_twist hJ.1.1 (wordPermutationMatrix n d p) 1 ρ
    rw [heq] at hρ
    simpa [conjSuperop] using hρ.symm
  · intro V ρ
    have hv := tensor_unitary n V.prop
    have hw := adjoint_unitary V.prop
    have hL : twist (tensorPower n V.val) V.valᴴ J ∈ optimalChoiSet f t := by
      refine ⟨twist_choi hJ.1 hv hw, ?_⟩
      rintro ⟨x, U⟩
      rw [fidelity_twist_unitary f hJ.1.1]
      exact hJ.2 (x, V * U)
    have heq := eq_of_minimum_energy hJ hmin hL (energy_twist J hv hw)
    have hρ := ofChoi_twist hJ.1.1 (tensorPower n V.val) V.valᴴ ρ
    rw [heq] at hρ
    rw [hρ, conj_comp, unitary_right V.prop]
    simp [conjSuperop]

end Optimization
end SymmetricOptimalChannel

/-- An optimal channel can be chosen to have both symmetries of Corollary 2.10. -/
theorem solution (n d : ℕ) (_hn : 1 ≤ n) (hd : 2 ≤ d)
    (f : Word n d → Fin d) (hf : WordSymmetric f) :
    ∃ Phi : Superop (Word n d) (Fin d), IsFunctionOptimal (fun _ => True) f Phi ∧
      PermutationInvariant Phi ∧ WordUnitaryEquivariant Phi := by
  exact SymmetricOptimalChannel.exists_symmetric_optimum f hf ⟨0, by omega⟩
