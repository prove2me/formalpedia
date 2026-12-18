-- Prove2me | solution 1 for QMA2QuantumSep.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:16.372502+00:00
-- url     : https://prove2.me/submissions/1c95f77d-cc14-4083-9ac8-81598bcf6093

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

open QMA2QuantumSep MvPolynomial
open scoped Matrix ComplexOrder

noncomputable section

namespace L55

abbrev Vars (D : ℕ) := (Fin D × Fin D) × (Fin D × Fin D)
abbrev Rg (D : ℕ) := MvPolynomial (Vars D) ℂ

def DegLe {ι κ : Type} {D : ℕ} (M : Matrix ι κ (Rg D)) (n : ℕ) : Prop :=
  ∀ i j, (M i j).totalDegree ≤ n

lemma degLe_mono {ι κ : Type} {D : ℕ} {M : Matrix ι κ (Rg D)} {a b : ℕ} (h : DegLe M a)
    (hab : a ≤ b) : DegLe M b := fun i j => le_trans (h i j) hab

lemma degLe_mapC {ι κ : Type} {D : ℕ} (V : Matrix ι κ ℂ) : DegLe (V.map (C : ℂ → Rg D)) 0 := by
  intro i j
  simp [Matrix.map_apply, totalDegree_C]

lemma degLe_mul {ι κ τ : Type} [Fintype κ] {D : ℕ} {M : Matrix ι κ (Rg D)} {N : Matrix κ τ (Rg D)}
    {a b : ℕ} (hM : DegLe M a) (hN : DegLe N b) : DegLe (M * N) (a + b) := by
  intro i j
  rw [Matrix.mul_apply]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
  exact le_trans (totalDegree_mul _ _) (add_le_add (hM i k) (hN k j))

lemma degLe_add {ι κ : Type} {D : ℕ} {M N : Matrix ι κ (Rg D)} {a : ℕ} (hM : DegLe M a)
    (hN : DegLe N a) : DegLe (M + N) a := by
  intro i j
  rw [Matrix.add_apply]
  exact le_trans (totalDegree_add _ _) (max_le (hM i j) (hN i j))

lemma degLe_kron {ι κ ι' κ' : Type} {D : ℕ} {M : Matrix ι κ (Rg D)} {N : Matrix ι' κ' (Rg D)}
    {a b : ℕ} (hM : DegLe M a) (hN : DegLe N b) :
    DegLe (Matrix.kroneckerMap (· * ·) M N) (a + b) := by
  intro i j
  rw [Matrix.kroneckerMap_apply]
  exact le_trans (totalDegree_mul _ _) (add_le_add (hM _ _) (hN _ _))

lemma degLe_one {ι : Type} [DecidableEq ι] {D : ℕ} : DegLe (1 : Matrix ι ι (Rg D)) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma degLe_single {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {D : ℕ} (i₀ : ι) (j₀ : κ) :
    DegLe (Matrix.single i₀ j₀ (1 : Rg D)) 0 := by
  intro i j
  rw [Matrix.single_apply]
  split_ifs <;> simp

def Pvar (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) (Rg D) := fun i j => X (i, j)

lemma degLe_Pvar (D : ℕ) : DegLe (Pvar D) 1 := by
  intro i j
  simp only [Pvar]
  exact le_of_eq (totalDegree_X _)

def oracleUPoly (D : ℕ) : Matrix (Bool × (Fin D × Fin D)) (Bool × (Fin D × Fin D)) (Rg D) :=
  Matrix.kroneckerMap (· * ·) (Matrix.single false false (1 : Rg D))
      (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) (Rg D)) +
    Matrix.kroneckerMap (· * ·) (Matrix.single true true (1 : Rg D)) (1 - (2 : Rg D) • Pvar D)

lemma degLe_oracleUPoly (D : ℕ) : DegLe (oracleUPoly D) 1 := by
  unfold oracleUPoly
  apply degLe_add
  · exact degLe_mono (degLe_kron (degLe_single _ _) degLe_one) (by norm_num)
  · have h1 : DegLe (1 - (2 : Rg D) • Pvar D) 1 := by
      intro i j
      rw [Matrix.sub_apply, Matrix.smul_apply]
      refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (degLe_one i j) (by norm_num)
      · refine le_trans (totalDegree_mul _ _) ?_
        have : (2 : Rg D).totalDegree = 0 := by
          rw [show (2 : Rg D) = C 2 from (map_ofNat C 2).symm]
          exact totalDegree_C _
        rw [this, zero_add]
        exact degLe_Pvar D i j
    exact degLe_mono (degLe_kron (degLe_single _ _) h1) (by norm_num)


section verifier

variable {Wit : Type} [Fintype Wit] [DecidableEq Wit] {D q : ℕ}

def oracleExtPoly (A : QVerifier Wit D q) :
    Matrix (Wit × Work D A.W) (Wit × Work D A.W) (Rg D) :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix Wit Wit (Rg D))
    (Matrix.kroneckerMap (· * ·) (oracleUPoly D) (1 : Matrix (Fin (A.W + 1)) (Fin (A.W + 1)) (Rg D)))

lemma degLe_oracleExtPoly (A : QVerifier Wit D q) : DegLe (oracleExtPoly A) 1 := by
  unfold oracleExtPoly
  have := degLe_kron (degLe_one (ι := Wit) (D := D))
    (degLe_kron (degLe_oracleUPoly D) (degLe_one (ι := Fin (A.W + 1)) (D := D)))
  simpa using this

def evolToPoly (A : QVerifier Wit D q) : ℕ → Matrix (Wit × Work D A.W) (Wit × Work D A.W) (Rg D)
  | 0 => (A.V 0).map C
  | k + 1 => (A.V (k + 1)).map C * oracleExtPoly A * evolToPoly A k

def evolStarToPoly (A : QVerifier Wit D q) :
    ℕ → Matrix (Wit × Work D A.W) (Wit × Work D A.W) (Rg D)
  | 0 => (A.V 0)ᴴ.map C
  | k + 1 => evolStarToPoly A k * oracleExtPoly A * (A.V (k + 1))ᴴ.map C

lemma degLe_evolToPoly (A : QVerifier Wit D q) (k : ℕ) : DegLe (evolToPoly A k) k := by
  induction k with
  | zero => exact degLe_mapC _
  | succ k ih =>
    have := degLe_mul (degLe_mul (degLe_mapC (A.V (k + 1))) (degLe_oracleExtPoly A)) ih
    exact degLe_mono this (by omega)

lemma degLe_evolStarToPoly (A : QVerifier Wit D q) (k : ℕ) : DegLe (evolStarToPoly A k) k := by
  induction k with
  | zero => exact degLe_mapC _
  | succ k ih =>
    have := degLe_mul (degLe_mul ih (degLe_oracleExtPoly A)) (degLe_mapC (A.V (k + 1))ᴴ)
    exact degLe_mono this (by omega)

def accPoly (A : QVerifier Wit D q) : Matrix Wit Wit (Rg D) :=
  fun a b => ((evolStarToPoly A q * A.acc.map (C : ℂ → Rg D) * evolToPoly A q :
    Matrix (Wit × Work D A.W) (Wit × Work D A.W) (Rg D)) (a, A.init) (b, A.init))

lemma degLe_accPoly (A : QVerifier Wit D q) : DegLe (accPoly A) (2 * q) := by
  intro a b
  have := degLe_mul (degLe_mul (degLe_evolStarToPoly A q) (degLe_mapC A.acc)) (degLe_evolToPoly A q)
  exact le_trans (this _ _) (by omega)

lemma degLe_pow {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Rg D)} {a : ℕ}
    (h : DegLe M a) (l : ℕ) : DegLe (M ^ l) (a * l) := by
  induction l with
  | zero => simpa using (degLe_one (ι := ι) (D := D))
  | succ l ih =>
    rw [pow_succ]
    have := degLe_mul ih h
    exact degLe_mono this (by rw [Nat.mul_succ])

lemma degree_trace {ι : Type} [Fintype ι] {M : Matrix ι ι (Rg D)} {a : ℕ} (h : DegLe M a) :
    M.trace.totalDegree ≤ a := by
  unfold Matrix.trace
  exact le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => h i i)

-- evaluation
lemma kron_map' {ι κ ι' κ' : Type} {S : Type} [CommRing S] (f : Rg D →+* S)
    (M : Matrix ι κ (Rg D)) (N : Matrix ι' κ' (Rg D)) :
    (Matrix.kroneckerMap (· * ·) M N).map f =
      Matrix.kroneckerMap (· * ·) (M.map f) (N.map f) := by
  ext i j
  simp [Matrix.kroneckerMap_apply, map_mul]

lemma oracleUPoly_map (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (oracleUPoly D).map (MvPolynomial.eval (fun e => P e.1 e.2)) = oracleU P := by
  unfold oracleUPoly oracleU
  rw [Matrix.map_add _ (map_add _), kron_map', kron_map']
  congr 2
  · ext i j
    simp [Matrix.single_apply]
    try (split_ifs <;> simp)
  · ext i j
    simp [Matrix.one_apply]
    try (split_ifs <;> simp)
  · ext i j
    simp [Matrix.single_apply]
    try (split_ifs <;> simp)
  · ext i j
    simp [Matrix.one_apply, Pvar]
    try (split_ifs <;> simp)

lemma oracleExtPoly_map (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (oracleExtPoly A).map (MvPolynomial.eval (fun e => P e.1 e.2)) = A.oracleExt P := by
  unfold oracleExtPoly QVerifier.oracleExt
  rw [kron_map', kron_map', oracleUPoly_map]
  congr 2
  · ext i j
    simp [Matrix.one_apply]
    try (split_ifs <;> simp)
  · ext i j
    simp [Matrix.one_apply]
    try (split_ifs <;> simp)

lemma mapC_map {ι κ : Type} (V : Matrix ι κ ℂ) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (V.map (C : ℂ → Rg D)).map (MvPolynomial.eval (fun e => P e.1 e.2)) = V := by
  ext i j
  simp

lemma evolToPoly_map (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (k : ℕ) : (evolToPoly A k).map (MvPolynomial.eval (fun e => P e.1 e.2)) = A.evolTo P k := by
  induction k with
  | zero => exact mapC_map _ _
  | succ k ih =>
    simp only [evolToPoly, QVerifier.evolTo]
    rw [Matrix.map_mul, Matrix.map_mul, ih, oracleExtPoly_map, mapC_map]

lemma oracleExt_herm (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : P.IsHermitian) : (A.oracleExt P)ᴴ = A.oracleExt P := by
  unfold QVerifier.oracleExt oracleU
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP.eq]
  congr 3
  simp

lemma evolStarToPoly_map (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : P.IsHermitian) (k : ℕ) :
    (evolStarToPoly A k).map (MvPolynomial.eval (fun e => P e.1 e.2)) = (A.evolTo P k)ᴴ := by
  induction k with
  | zero => exact mapC_map _ _
  | succ k ih =>
    simp only [evolStarToPoly, QVerifier.evolTo]
    rw [Matrix.map_mul, Matrix.map_mul, ih, oracleExtPoly_map, mapC_map,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, oracleExt_herm A P hP, Matrix.mul_assoc]

lemma accPoly_map (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hP : P.IsHermitian) :
    (accPoly A).map (MvPolynomial.eval (fun e => P e.1 e.2)) = A.acceptOp P := by
  ext a b
  rw [Matrix.map_apply]
  unfold accPoly QVerifier.acceptOp QVerifier.evol
  have h := congrFun (congrFun (show (evolStarToPoly A q * A.acc.map (C : ℂ → Rg D) *
      evolToPoly A q).map (MvPolynomial.eval (fun e => P e.1 e.2)) =
      (A.evolTo P q)ᴴ * A.acc * A.evolTo P q by
    rw [Matrix.map_mul, Matrix.map_mul, evolStarToPoly_map A P hP, evolToPoly_map, mapC_map])
    (a, A.init)) (b, A.init)
  rw [Matrix.map_apply] at h
  exact h

end verifier

end L55

namespace L55b

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma spec_form (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun j => ((hM.eigenvalues j : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := hM.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma trace_pow_eq (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (l : ℕ) :
    (M ^ l).trace = ∑ j, ((hM.eigenvalues j : ℝ) : ℂ) ^ l := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hM.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hM.eigenvectorUnitary.2
  set Dg := Matrix.diagonal (fun j => ((hM.eigenvalues j : ℝ) : ℂ)) with hDg
  have hpow : ∀ l : ℕ, M ^ l = U * Dg ^ l * star U := by
    intro l
    induction l with
    | zero => simp [hU2]
    | succ l ih =>
      rw [pow_succ, ih, spec_form M hM, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
  rw [hpow l, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, hDg,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

lemma rayleigh_eq (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (v : ι → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = ∑ j, ((hM.eigenvalues j : ℝ) : ℂ) *
      (Complex.normSq ((star (hM.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) j) : ℂ) := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set w := star U *ᵥ v with hw
  conv_lhs => rw [spec_form M hM]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have : star v ᵥ* U = star w := by
    rw [hw, Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [this]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

lemma normsq_unitary (U : Matrix ι ι ℂ) (hU2 : U * star U = 1) (v : ι → ℂ) :
    ∑ j, Complex.normSq ((star U *ᵥ v) j) = ∑ j, Complex.normSq (v j) := by
  have h : star (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.star_eq_conjTranspose, hU2, Matrix.one_mulVec]
  have e : ∀ u : ι → ℂ, star u ⬝ᵥ u = ((∑ j, Complex.normSq (u j) : ℝ) : ℂ) := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [e, e] at h
  exact_mod_cast h

end L55b

end

/-- Lemma 5.5 (trace power method, arXiv:2609.02865v1, p. 15). Fix a QMA query verifier `V` with an
`m`-qubit witness and `q` queries to `U_P`, with acceptance operator `M_P` and `λ(P) = λ_max(M_P)`.
For every positive integer `ℓ`, the function `H_ℓ(P) = tr(M_P^ℓ)` is a real polynomial of degree at
most `2qℓ` in the entries of `P`, and `λ(P)^ℓ ≤ H_ℓ(P) ≤ 2^m λ(P)^ℓ`.

Here `P` ranges over the orthogonal projectors on `ℂ^D ⊗ ℂ^D` (the operators specifying an oracle
`U_P`); "a real polynomial of degree at most `2qℓ` in the entries of `P`" is a polynomial `F` in the
entries `P_{(a,b),(a',b')}` of total degree `≤ 2qℓ` that agrees with `H_ℓ` on every such `P`, where
`H_ℓ(P)` is real. -/
theorem solution {D m q : ℕ} (A : QMAQueryVerifier D m q) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ F : MvPolynomial ((Fin D × Fin D) × (Fin D × Fin D)) ℂ, F.totalDegree ≤ 2 * q * ℓ ∧
      ∀ P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, P.IsHermitian → P * P = P →
        MvPolynomial.eval (fun e => P e.1 e.2) F = ((A.acceptOp P) ^ ℓ).trace ∧
        ((A.acceptOp P) ^ ℓ).trace.im = 0 ∧
        A.maxAccept P ^ ℓ ≤ ((A.acceptOp P) ^ ℓ).trace.re ∧
        ((A.acceptOp P) ^ ℓ).trace.re ≤ 2 ^ m * A.maxAccept P ^ ℓ  := by
  refine ⟨(L55.accPoly A ^ ℓ).trace, ?_, ?_⟩
  · have := L55.degree_trace (L55.degLe_pow (L55.degLe_accPoly A) ℓ)
    exact this
  · intro P hP hPP
    set M := A.acceptOp P with hMdef
    have heval : MvPolynomial.eval (fun e => P e.1 e.2) ((L55.accPoly A ^ ℓ).trace) =
        (M ^ ℓ).trace := by
      rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
        L55.accPoly_map A P hP]
    have hMpsd : M.PosSemidef := by
      have hacc : A.accᴴ * A.acc = A.acc := by rw [A.acc_proj.1.eq]; exact A.acc_proj.2
      have h1 : ((A.evol P)ᴴ * A.acc * A.evol P).PosSemidef := by
        have := Matrix.posSemidef_conjTranspose_mul_self (A.acc * A.evol P)
        rw [Matrix.conjTranspose_mul] at this
        have e : (A.evol P)ᴴ * A.accᴴ * (A.acc * A.evol P) = (A.evol P)ᴴ * A.acc * A.evol P := by
          rw [Matrix.mul_assoc (A.evol P)ᴴ, ← Matrix.mul_assoc A.accᴴ, hacc, Matrix.mul_assoc]
        rwa [e] at this
      exact h1.submatrix (fun a => (a, A.init))
    have hM := hMpsd.1
    set U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
      (hM.eigenvectorUnitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) with hU
    have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hM.eigenvectorUnitary.2
    have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hM.eigenvectorUnitary.2
    have hev0 : ∀ j, 0 ≤ hM.eigenvalues j := fun j => hMpsd.eigenvalues_nonneg j
    have htrR : (M ^ ℓ).trace = ((∑ j, hM.eigenvalues j ^ ℓ : ℝ) : ℂ) := by
      rw [L55b.trace_pow_eq M hM ℓ]
      push_cast
      rfl
    have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty := Finset.univ_nonempty
    set lmax := Finset.univ.sup' hne hM.eigenvalues with hlmax
    obtain ⟨jmax, -, hjmax0⟩ := Finset.exists_mem_eq_sup' hne hM.eigenvalues
    have hjmax : lmax = hM.eigenvalues jmax := hjmax0
    have hle : ∀ j, hM.eigenvalues j ≤ lmax := fun j => Finset.le_sup' hM.eigenvalues
      (Finset.mem_univ j)
    have hmax : A.maxAccept P = lmax := by
      unfold QVerifier.maxAccept
      apply IsGreatest.csSup_eq
      constructor
      · refine ⟨U *ᵥ Pi.single jmax 1, ?_, ?_⟩
        · have := L55b.normsq_unitary (star U) (by rw [star_star]; exact hU1)
            (Pi.single jmax (1 : ℂ))
          rw [star_star] at this
          unfold IsUnitVec
          rw [this, Finset.sum_eq_single jmax]
          · simp
          · intro b _ hb
            simp [hb]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · rw [L55b.rayleigh_eq M hM, Matrix.mulVec_mulVec]
          rw [← hU, hU1, Matrix.one_mulVec, Finset.sum_eq_single jmax]
          · simpa using hjmax
          · intro b _ hb
            simp [hb]
          · intro h
            exact absurd (Finset.mem_univ _) h
      · rintro r ⟨v, hv, rfl⟩
        rw [L55b.rayleigh_eq M hM v]
        have hw := L55b.normsq_unitary U hU2 v
        unfold IsUnitVec at hv
        rw [hv] at hw
        have : (∑ j, ((hM.eigenvalues j : ℝ) : ℂ) *
            (Complex.normSq ((star U *ᵥ v) j) : ℂ)).re =
            ∑ j, hM.eigenvalues j * Complex.normSq ((star U *ᵥ v) j) := by
          rw [Complex.re_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
        rw [← hU, this]
        calc ∑ j, hM.eigenvalues j * Complex.normSq ((star U *ᵥ v) j)
            ≤ ∑ j, lmax * Complex.normSq ((star U *ᵥ v) j) :=
              Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hle j)
                (Complex.normSq_nonneg _))
          _ = lmax := by rw [← Finset.mul_sum, hw, mul_one]
    refine ⟨heval, ?_, ?_, ?_⟩
    · rw [htrR, Complex.ofReal_im]
    · rw [htrR, Complex.ofReal_re, hmax, hjmax]
      exact Finset.single_le_sum (f := fun j => hM.eigenvalues j ^ ℓ)
        (fun j _ => pow_nonneg (hev0 j) ℓ) (Finset.mem_univ jmax)
    · rw [htrR, Complex.ofReal_re, hmax]
      calc ∑ j, hM.eigenvalues j ^ ℓ ≤ ∑ _j : Fin m → Bool, lmax ^ ℓ :=
            Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (hev0 j) (hle j) ℓ)
        _ = 2 ^ m * lmax ^ ℓ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp [Fintype.card_fun]
