-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P66.twoSidedFactorizedAncilla
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:52:06.322274+00:00
-- url     : https://prove2.me/submissions/4d0288d5-f0b4-42d0-9929-aca67005135a

import Definitions.hex_92.hex_ca.Def_QAlgorithms_Papers_Independent_Intakethird100_P66

noncomputable section

open MeasureTheory QAlgorithms ClassicalShadows

open scoped Matrix ComplexConjugate ENNReal

open QAlgorithms.Papers.Independent.Intakethird100.P66

attribute [local instance] Classical.propDecidable Classical.typeDecidableEq

namespace P66Aux

lemma kronAll_mul {m : ℕ} (A B : Fin m → Matrix Bool Bool ℂ) :
    kronAll A * kronAll B = kronAll (fun q => A q * B q) := by
  ext y z
  simp only [kronAll, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

lemma kronAll_conjTranspose {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    (kronAll A)ᴴ = kronAll (fun q => (A q)ᴴ) := by
  ext y z
  simp [kronAll, Matrix.conjTranspose_apply]

lemma kronAll_one {m : ℕ} : kronAll (fun _ : Fin m => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp only [kronAll, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma kronAll_smul {m : ℕ} (c : Fin m → ℂ) (A : Fin m → Matrix Bool Bool ℂ) :
    kronAll (fun q => c q • A q) = (∏ q, c q) • kronAll A := by
  ext y z
  simp [kronAll, Finset.prod_mul_distrib]

lemma toMatrix_eq {m : ℕ} (P : Stabilizer.PauliString m) :
    P.toMatrix = Complex.I ^ P.phase.val • kronAll (fun q => (P.ops q).mat) := by
  ext y z
  simp [Stabilizer.PauliString.toMatrix, kronAll]


/-- Single-qubit gates: identity, sqrt-X type, sqrt-Y type (up to phase). -/
def gate : Fin 3 → Matrix Bool Bool ℂ
  | 0 => 1
  | 1 => Matrix.of fun a b => if a = b then (⟨1/2, 1/2⟩ : ℂ) else ⟨1/2, -1/2⟩
  | 2 => Matrix.of fun a b => if (!a && b) = true then (⟨-1/2, -1/2⟩ : ℂ) else ⟨1/2, 1/2⟩

lemma gate_unitary (i : Fin 3) : gate i * (gate i)ᴴ = 1 ∧ (gate i)ᴴ * gate i = 1 := by
  fin_cases i <;> constructor <;> ext a b <;> cases a <;> cases b <;>
    simp [gate, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> norm_num

def conjTab : Fin 3 → Stabilizer.Pauli → Bool × Stabilizer.Pauli
  | 0, p => (false, p)
  | 1, .I => (false, .I)
  | 1, .X => (false, .X)
  | 1, .Y => (false, .Z)
  | 1, .Z => (true, .Y)
  | 2, .I => (false, .I)
  | 2, .X => (true, .Z)
  | 2, .Y => (false, .Y)
  | 2, .Z => (false, .X)

def conjTab' : Fin 3 → Stabilizer.Pauli → Bool × Stabilizer.Pauli
  | 0, p => (false, p)
  | 1, .I => (false, .I)
  | 1, .X => (false, .X)
  | 1, .Y => (true, .Z)
  | 1, .Z => (false, .Y)
  | 2, .I => (false, .I)
  | 2, .X => (false, .Z)
  | 2, .Y => (false, .Y)
  | 2, .Z => (true, .X)

lemma gate_conj (i : Fin 3) (p : Stabilizer.Pauli) :
      gate i * p.mat * (gate i)ᴴ =
        (if (conjTab i p).1 then (-1 : ℂ) else 1) • (conjTab i p).2.mat := by
  fin_cases i <;> cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [gate, conjTab, Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> norm_num

lemma gate_conj' (i : Fin 3) (p : Stabilizer.Pauli) :
      (gate i)ᴴ * p.mat * gate i =
        (if (conjTab' i p).1 then (-1 : ℂ) else 1) • (conjTab' i p).2.mat := by
  fin_cases i <;> cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [gate, conjTab', Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> norm_num


lemma I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma sign_prod {m : ℕ} (s : Fin m → Bool) :
    ∃ e : ZMod 4, (∏ q, (if s q then (-1 : ℂ) else 1)) = Complex.I ^ e.val := by
  classical
  suffices h : ∀ t : Finset (Fin m), ∃ e : ZMod 4,
      (∏ q ∈ t, (if s q then (-1 : ℂ) else 1)) = Complex.I ^ e.val from h _
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert q t hq ih =>
    obtain ⟨e, he⟩ := ih
    rw [Finset.prod_insert hq, he]
    by_cases hs : s q
    · refine ⟨2 + e, ?_⟩
      rw [I_pow_val_add, if_pos hs]
      have : (2 : ZMod 4).val = 2 := rfl
      rw [this, Complex.I_sq]
    · exact ⟨e, by rw [if_neg hs, one_mul]⟩

lemma conj_pauli_aux {m : ℕ} (G : Fin m → Matrix Bool Bool ℂ)
    (T : Fin m → Stabilizer.Pauli → Bool × Stabilizer.Pauli)
    (hT : ∀ q p, G q * p.mat * (G q)ᴴ = (if (T q p).1 then (-1 : ℂ) else 1) • (T q p).2.mat)
    (P : Stabilizer.PauliString m) :
    ∃ P' : Stabilizer.PauliString m, kronAll G * P.toMatrix * (kronAll G)ᴴ = P'.toMatrix := by
  obtain ⟨e, he⟩ := sign_prod (fun q => (T q (P.ops q)).1)
  refine ⟨⟨P.phase + e, fun q => (T q (P.ops q)).2⟩, ?_⟩
  rw [toMatrix_eq, toMatrix_eq, kronAll_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    kronAll_mul, kronAll_mul]
  simp only [hT]
  rw [kronAll_smul, he, smul_smul, I_pow_val_add]

lemma normalizer_of {m : ℕ} (g : Matrix.unitaryGroup (Qubits m) ℂ)
    (h1 : ∀ P : Stabilizer.PauliString m, ∃ P' : Stabilizer.PauliString m,
      (g : Space m) * P.toMatrix * star (g : Space m) = P'.toMatrix)
    (h2 : ∀ P : Stabilizer.PauliString m, ∃ P' : Stabilizer.PauliString m,
      star (g : Space m) * P.toMatrix * (g : Space m) = P'.toMatrix) :
    g ∈ Clifford.normalizer m := by
  have key : ∀ k : Matrix.unitaryGroup (Qubits m) ℂ,
      (∀ P : Stabilizer.PauliString m, ∃ P' : Stabilizer.PauliString m,
        (k : Space m) * P.toMatrix * star (k : Space m) = P'.toMatrix) →
      ∀ h ∈ pauliGroup m, k * h * k⁻¹ ∈ pauliGroup m := by
    intro k hk h hh
    have : pauliGroup m ≤ (pauliGroup m).comap (MulAut.conj k).toMonoidHom := by
      unfold pauliGroup
      rw [Subgroup.closure_le]
      rintro u ⟨P, hP⟩
      obtain ⟨P', hP'⟩ := hk P
      apply Subgroup.subset_closure
      refine ⟨P', ?_⟩
      simp [MulAut.conj_apply, hP, hP']
    exact this hh
  unfold Clifford.normalizer
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · exact key g h1 h
  · intro hh
    have := key g⁻¹ (by simpa using h2) _ hh
    simpa [mul_assoc] using this


def localV {m : ℕ} (c : Fin m → Fin 3) : Space m := kronAll (fun q => gate (c q))

lemma localV_unitary {m : ℕ} (c : Fin m → Fin 3) : localV c ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, localV, kronAll_conjTranspose,
    kronAll_mul]
  simp only [(gate_unitary _).1]
  exact kronAll_one

lemma localV_normalizer {m : ℕ} (c : Fin m → Fin 3) :
    (⟨localV c, localV_unitary c⟩ : Matrix.unitaryGroup (Qubits m) ℂ) ∈ Clifford.normalizer m := by
  apply normalizer_of
  · intro P
    simp only [Matrix.star_eq_conjTranspose]
    exact conj_pauli_aux _ (fun q => conjTab (c q)) (fun q p => gate_conj (c q) p) P
  · intro P
    simp only [Matrix.star_eq_conjTranspose]
    have := conj_pauli_aux (fun q => (gate (c q))ᴴ) (fun q => conjTab' (c q))
      (fun q p => by rw [Matrix.conjTranspose_conjTranspose]; exact gate_conj' (c q) p) P
    simpa [localV, kronAll_conjTranspose] using this

lemma rowProj_eq {m : ℕ} (U : Space m) (b : Qubits m) :
    (Matrix.of fun x y => conj (U b x) * U b y) = Uᴴ * Matrix.single b b 1 * U := by
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma conj_cancel {m : ℕ} (W V E : Space m) (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1)
    (hV : V * Vᴴ = 1)
    (h : ∀ X, W * X * Wᴴ = V * X * Vᴴ) : Wᴴ * E * W = Vᴴ * E * V := by
  have h1 : W * (Wᴴ * E * W) * Wᴴ = E := by
    simp only [← mul_assoc, hW, one_mul]; rw [mul_assoc, hW, mul_one]
  have h2 : W * (Vᴴ * E * V) * Wᴴ = E := by
    rw [h]; simp only [← mul_assoc, hV, one_mul]; rw [mul_assoc, hV, mul_one]
  have : W * (Wᴴ * E * W) * Wᴴ = W * (Vᴴ * E * V) * Wᴴ := h1.trans h2.symm
  have e : ∀ A : Space m, Wᴴ * (W * A * Wᴴ) * W = A := by
    intro A
    rw [← mul_assoc Wᴴ, ← mul_assoc Wᴴ, hW', one_mul, mul_assoc, hW', mul_one]
  have := congrArg (fun Y => Wᴴ * Y * W) this
  simp only [e] at this
  exact this

lemma global_proj_local {m : ℕ} [Fintype (Clifford.ProjectiveGroup m)] (c : Fin m → Fin 3)
    (b : Qubits m) :
    (globalFrame m).projector (Quotient.mk (Clifford.phaseSetoid m)
      ⟨⟨localV c, localV_unitary c⟩, localV_normalizer c⟩) b =
      (localV c)ᴴ * Matrix.single b b 1 * localV c := by
  show (Matrix.of fun x y => _) = _
  rw [rowProj_eq]
  set r := Clifford.representative (Quotient.mk (Clifford.phaseSetoid m)
      ⟨⟨localV c, localV_unitary c⟩, localV_normalizer c⟩)
  have hr : (Clifford.phaseSetoid m).r r ⟨⟨localV c, localV_unitary c⟩, localV_normalizer c⟩ :=
    Quotient.mk_out (s := Clifford.phaseSetoid m) _
  have hW := Matrix.mem_unitaryGroup_iff.mp r.val.2
  have hW' := Matrix.mem_unitaryGroup_iff'.mp r.val.2
  have hV := Matrix.mem_unitaryGroup_iff.mp (localV_unitary c)
  rw [Matrix.star_eq_conjTranspose] at hW hW' hV
  apply conj_cancel _ _ _ hW hW' hV
  intro X
  have := congrFun hr X
  simpa [conjSuperop] using this


lemma top_of_singles {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule ℂ (Matrix ι ι ℂ))
    (h : ∀ y z, Matrix.single y z (1 : ℂ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun z _ => ?_
  have : Matrix.single y z (X y z) = X y z • Matrix.single y z (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (h y z)

lemma single_kron {m : ℕ} (y z : Qubits m) :
    Matrix.single y z (1 : ℂ) = kronAll (fun q => Matrix.single (y q) (z q) 1) := by
  ext u v
  simp only [kronAll, Matrix.of_apply, Matrix.single_apply]
  by_cases h : y = u ∧ z = v
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ q, ¬ (y q = u q ∧ z q = v q) := by
      by_contra hc
      push_neg at hc
      exact h ⟨funext fun q => (hc q).1, funext fun q => (hc q).2⟩
    obtain ⟨q, hq⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])).symm

lemma kronAll_span {m : ℕ} {ι : Type*} [Fintype ι] (f : ι → Matrix Bool Bool ℂ)
    (hf : Submodule.span ℂ (Set.range f) = ⊤) :
    Submodule.span ℂ (Set.range fun σ : Fin m → ι => kronAll (fun q => f (σ q))) = ⊤ := by
  classical
  apply top_of_singles
  intro y z
  have hc : ∀ q, ∃ c : ι → ℂ, ∑ i, c i • f i = Matrix.single (y q) (z q) (1 : ℂ) := by
    intro q
    have : Matrix.single (y q) (z q) (1 : ℂ) ∈ Submodule.span ℂ (Set.range f) := by
      rw [hf]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose c hc using hc
  have heq : Matrix.single y z (1 : ℂ) =
      ∑ σ : Fin m → ι, (∏ q, c q (σ q)) • kronAll (fun q => f (σ q)) := by
    rw [single_kron]
    simp only [← hc]
    ext u v
    simp only [kronAll, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [heq]
  exact Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

def gateFam (s : Fin 3 × Bool) : Matrix Bool Bool ℂ :=
  (gate s.1)ᴴ * Matrix.single s.2 s.2 1 * gate s.1

lemma gateFam_span : Submodule.span ℂ (Set.range gateFam) = ⊤ := by
  apply top_of_singles
  have m00 : gateFam (0, false) ∈ Submodule.span ℂ (Set.range gateFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have m01 : gateFam (0, true) ∈ Submodule.span ℂ (Set.range gateFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have m1 : gateFam (1, false) ∈ Submodule.span ℂ (Set.range gateFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have m2 : gateFam (2, false) ∈ Submodule.span ℂ (Set.range gateFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  intro y z
  cases y <;> cases z
  · convert m00 using 1
    ext a b; cases a <;> cases b <;> simp [gateFam, gate, Matrix.mul_apply]
  · have : Matrix.single false true (1 : ℂ) =
        (⟨1/2, -1/2⟩ : ℂ) • (gateFam (0, false) + gateFam (0, true)) - gateFam (2, false)
          + Complex.I • gateFam (1, false) := by
      ext a b; cases a <;> cases b <;>
        simp [gateFam, gate, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff,
          Complex.mul_re, Complex.mul_im] <;> norm_num
    rw [this]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.add_mem _ m00 m01)) m2) (Submodule.smul_mem _ _ m1)
  · have : Matrix.single true false (1 : ℂ) =
        (⟨1/2, 1/2⟩ : ℂ) • (gateFam (0, false) + gateFam (0, true)) - gateFam (2, false)
          - Complex.I • gateFam (1, false) := by
      ext a b; cases a <;> cases b <;>
        simp [gateFam, gate, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ext_iff,
          Complex.mul_re, Complex.mul_im] <;> norm_num
    rw [this]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.add_mem _ m00 m01)) m2) (Submodule.smul_mem _ _ m1)
  · convert m01 using 1
    ext a b; cases a <;> cases b <;> simp [gateFam, gate, Matrix.mul_apply]


def Spans {m : ℕ} (F : BasisChoiceFrame m) : Prop :=
  Submodule.span ℂ (Set.range fun s : F.Basis × Qubits m => F.projector s.1 s.2) = ⊤

def Herm {m : ℕ} (F : BasisChoiceFrame m) : Prop :=
  ∀ a b, (F.projector a b)ᴴ = F.projector a b

lemma global_spans (m : ℕ) [Fintype (Clifford.ProjectiveGroup m)] : Spans (globalFrame m) := by
  unfold Spans
  rw [eq_top_iff, ← kronAll_span (m := m) gateFam gateFam_span]
  apply Submodule.span_mono
  rintro _ ⟨σ, rfl⟩
  refine ⟨(Quotient.mk (Clifford.phaseSetoid m)
      ⟨⟨localV (fun q => (σ q).1), localV_unitary _⟩, localV_normalizer _⟩,
      fun q => (σ q).2), ?_⟩
  simp only
  rw [global_proj_local, localV, kronAll_conjTranspose, single_kron, kronAll_mul, kronAll_mul]
  rfl

lemma global_herm (m : ℕ) [Fintype (Clifford.ProjectiveGroup m)] : Herm (globalFrame m) := by
  intro a b
  ext x y
  simp [globalFrame, Matrix.conjTranspose_apply, mul_comm]

def pauliFam (s : GroundStateLearning.Axis × Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (1 + (if s.2 then (1 : ℂ) else -1) • s.1.mat)

lemma pauli_proj {m : ℕ} (a : GroundStateLearning.ShadowLabel m) (b : Qubits m) :
    (pauliFrame m).projector a b =
      kronAll (fun j => pauliFam ((a j).1, if b j then !(a j).2 else (a j).2)) := by
  show ((3 : ℂ) ^ m) • GroundStateLearning.pauliPOVM _ = _
  rw [GroundStateLearning.pauliPOVM, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  rfl

lemma pauliFam_span : Submodule.span ℂ (Set.range pauliFam) = ⊤ := by
  apply top_of_singles
  have mZ0 : pauliFam (.Z, true) ∈ Submodule.span ℂ (Set.range pauliFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have mZ1 : pauliFam (.Z, false) ∈ Submodule.span ℂ (Set.range pauliFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have mX : pauliFam (.X, true) ∈ Submodule.span ℂ (Set.range pauliFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  have mY : pauliFam (.Y, true) ∈ Submodule.span ℂ (Set.range pauliFam) :=
    Submodule.subset_span ⟨_, rfl⟩
  intro y z
  cases y <;> cases z
  · convert mZ0 using 1
    ext a b; cases a <;> cases b <;> simp [pauliFam, GroundStateLearning.Axis.mat, pauliZ] <;> norm_num
  · have : Matrix.single false true (1 : ℂ) =
        pauliFam (.X, true) + Complex.I • pauliFam (.Y, true)
          - (⟨1/2, 1/2⟩ : ℂ) • (pauliFam (.Z, true) + pauliFam (.Z, false)) := by
      ext a b; cases a <;> cases b <;>
        simp [pauliFam, GroundStateLearning.Axis.mat, pauliX, pauliY, pauliZ, Complex.ext_iff] <;> norm_num
    rw [this]
    exact Submodule.sub_mem _ (Submodule.add_mem _ mX (Submodule.smul_mem _ _ mY))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ mZ0 mZ1))
  · have : Matrix.single true false (1 : ℂ) =
        pauliFam (.X, true) - Complex.I • pauliFam (.Y, true)
          - (⟨1/2, -1/2⟩ : ℂ) • (pauliFam (.Z, true) + pauliFam (.Z, false)) := by
      ext a b; cases a <;> cases b <;>
        simp [pauliFam, GroundStateLearning.Axis.mat, pauliX, pauliY, pauliZ, Complex.ext_iff] <;> norm_num
    rw [this]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ mX (Submodule.smul_mem _ _ mY))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ mZ0 mZ1))
  · convert mZ1 using 1
    ext a b; cases a <;> cases b <;> simp [pauliFam, GroundStateLearning.Axis.mat, pauliZ] <;> norm_num

lemma pauli_spans (m : ℕ) : Spans (pauliFrame m) := by
  unfold Spans
  rw [eq_top_iff, ← kronAll_span (m := m) pauliFam pauliFam_span]
  apply Submodule.span_mono
  rintro _ ⟨σ, rfl⟩
  refine ⟨(σ, fun _ => false), ?_⟩
  simp only
  rw [pauli_proj]
  simp

lemma pauliFam_herm (s : GroundStateLearning.Axis × Bool) : (pauliFam s)ᴴ = pauliFam s := by
  rcases s with ⟨ax, b⟩
  cases ax <;> cases b <;> ext i j <;> cases i <;> cases j <;>
    simp [pauliFam, GroundStateLearning.Axis.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply,
      Complex.ext_iff] <;> norm_num

lemma pauli_herm (m : ℕ) : Herm (pauliFrame m) := by
  intro a b
  have h := pauli_proj (m := m) a b
  rw [h, kronAll_conjTranspose]
  simp only [pauliFam_herm]


lemma amt_apply {a b : ℕ} (A : Space a) (B : Space b) (x y : Qubits (a + b)) :
    appendMatrixTensor A B x y = A (qubitsAppendEquiv a b x).1 (qubitsAppendEquiv a b y).1 *
      B (qubitsAppendEquiv a b x).2 (qubitsAppendEquiv a b y).2 := rfl

lemma amt_herm {a b : ℕ} (A : Space a) (B : Space b) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (appendMatrixTensor A B)ᴴ = appendMatrixTensor A B := by
  ext x y
  rw [Matrix.conjTranspose_apply, amt_apply, amt_apply, star_mul']
  rw [← Matrix.conjTranspose_apply A, ← Matrix.conjTranspose_apply B, hA, hB]

lemma tensor_herm {a b : ℕ} (F : BasisChoiceFrame a) (G : BasisChoiceFrame b)
    (hF : Herm F) (hG : Herm G) : Herm (tensorFrame F G) := by
  intro u x
  exact amt_herm _ _ (hF _ _) (hG _ _)

lemma amt_sum {a b : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (P : ι → Space a)
    (d : κ → ℂ) (Q : κ → Space b) :
    appendMatrixTensor (∑ i, c i • P i) (∑ k, d k • Q k) =
      ∑ i, ∑ k, (c i * d k) • appendMatrixTensor (P i) (Q k) := by
  ext x y
  simp only [amt_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma single_amt {a b : ℕ} (y z : Qubits (a + b)) :
    Matrix.single y z (1 : ℂ) = appendMatrixTensor
      (Matrix.single (qubitsAppendEquiv a b y).1 (qubitsAppendEquiv a b z).1 1)
      (Matrix.single (qubitsAppendEquiv a b y).2 (qubitsAppendEquiv a b z).2 1) := by
  ext u v
  rw [amt_apply]
  simp only [Matrix.single_apply]
  have hy : y = u ↔ (qubitsAppendEquiv a b y).1 = (qubitsAppendEquiv a b u).1 ∧
      (qubitsAppendEquiv a b y).2 = (qubitsAppendEquiv a b u).2 := by
    rw [← Prod.ext_iff]; exact (qubitsAppendEquiv a b).injective.eq_iff.symm
  have hz : z = v ↔ (qubitsAppendEquiv a b z).1 = (qubitsAppendEquiv a b v).1 ∧
      (qubitsAppendEquiv a b z).2 = (qubitsAppendEquiv a b v).2 := by
    rw [← Prod.ext_iff]; exact (qubitsAppendEquiv a b).injective.eq_iff.symm
  simp only [hy, hz]
  clear hy hz
  split_ifs <;> first | (exfalso; tauto) | simp

lemma tensor_spans {a b : ℕ} (F : BasisChoiceFrame a) (G : BasisChoiceFrame b)
    (hF : Spans F) (hG : Spans G) : Spans (tensorFrame F G) := by
  unfold Spans at *
  apply top_of_singles
  intro y z
  have h1 : Matrix.single (qubitsAppendEquiv a b y).1 (qubitsAppendEquiv a b z).1 (1 : ℂ) ∈
      Submodule.span ℂ (Set.range fun s : F.Basis × Qubits a => F.projector s.1 s.2) := by
    rw [hF]; trivial
  have h2 : Matrix.single (qubitsAppendEquiv a b y).2 (qubitsAppendEquiv a b z).2 (1 : ℂ) ∈
      Submodule.span ℂ (Set.range fun s : G.Basis × Qubits b => G.projector s.1 s.2) := by
    rw [hG]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h2
  rw [single_amt, ← hc, ← hd, amt_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨((i.1, k.1), (qubitsAppendEquiv a b).symm (i.2, k.2)), ?_⟩
  simp [tensorFrame]


lemma sum_comm3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (g : α → β → γ → M) :
    ∑ x, ∑ y, ∑ z, g x y z = ∑ y, ∑ z, ∑ x, g x y z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma channel_trace_form {m : ℕ} (F : BasisChoiceFrame m) (X : Space m) :
    basisMeasurementChannel F X = ((Fintype.card F.Basis : ℂ))⁻¹ •
      ∑ s : F.Basis × Qubits m, (F.projector s.1 s.2 * X).trace • F.projector s.1 s.2 := by
  ext i j
  simp only [basisMeasurementChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun k _ => sum_comm3 _).trans ?_
  refine (sum_comm3 _).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring


lemma trace_real {m : ℕ} (P R : Space m) (hP : Pᴴ = P) (hR : Rᴴ = R) :
    (((P * R).trace.re : ℝ) : ℂ) = (P * R).trace := by
  have h : star (P * R).trace = (P * R).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP, hR, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp h

lemma channel_injective {m : ℕ} (F : BasisChoiceFrame m) (hH : Herm F) (hS : Spans F) :
    Function.Injective (basisMeasurementChannel F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  rw [channel_trace_form] at hX
  have hcard : (Fintype.card F.Basis : ℂ) ≠ 0 := by
    have := Fintype.card_pos (α := F.Basis); exact_mod_cast this.ne'
  have hsum : ∑ s : F.Basis × Qubits m, (F.projector s.1 s.2 * X).trace • F.projector s.1 s.2 = 0 := by
    have := congrArg (fun Y => (Fintype.card F.Basis : ℂ) • Y) hX
    simpa [smul_smul, mul_inv_cancel₀ hcard] using this
  -- take trace against Xᴴ
  have htr := congrArg (fun Y => (Xᴴ * Y).trace) hsum
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_zero, Matrix.trace_zero] at htr
  have hconj : ∀ s : F.Basis × Qubits m,
      (Xᴴ * F.projector s.1 s.2).trace = star (F.projector s.1 s.2 * X).trace := by
    intro s
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH]
  simp only [hconj] at htr
  have hre : ∑ s : F.Basis × Qubits m, Complex.normSq (F.projector s.1 s.2 * X).trace = 0 := by
    have := congrArg Complex.re htr
    simp only [Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hzero : ∀ s : F.Basis × Qubits m, (F.projector s.1 s.2 * X).trace = 0 := by
    intro s
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Complex.normSq_nonneg _)).mp hre s
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp this
  have hall : ∀ Y ∈ Submodule.span ℂ (Set.range fun s : F.Basis × Qubits m =>
      F.projector s.1 s.2), (Y * X).trace = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hzero s
    | zero => simp
    | add x y _ _ hx hy => simp [Matrix.add_mul, Matrix.trace_add, hx, hy]
    | smul c x _ hx => simp [Matrix.smul_mul, Matrix.trace_smul, hx]
  have := hall Xᴴ (by rw [hS]; trivial)
  open scoped ComplexOrder in
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp this

lemma paper_ok {m : ℕ} {F : BasisChoiceFrame m} (hF : PaperFrame F) : Herm F ∧ Spans F := by
  have hC : ∀ {m : ℕ} {F : BasisChoiceFrame m}, CliffordBlocks F → Herm F ∧ Spans F := by
    intro m F h
    induction h with
    | empty => exact ⟨pauli_herm 0, pauli_spans 0⟩
    | global m => exact ⟨global_herm m, global_spans m⟩
    | blocks _ _ ih1 ih2 => exact ⟨tensor_herm _ _ ih1.1 ih2.1, tensor_spans _ _ ih1.2 ih2.2⟩
  cases hF with
  | pauli => exact ⟨pauli_herm _, pauli_spans _⟩
  | clifford h => exact hC h

lemma choi_herm {n : ℕ} (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) :
    (processChoi E)ᴴ = processChoi E := by
  obtain ⟨k, K, _, hK⟩ := hE
  ext x y
  simp only [Matrix.conjTranspose_apply, processChoi, Matrix.of_apply, hK, krausApply,
    Matrix.sum_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]



/-! ## Symmetry of frames -/

def zeroQ (m : ℕ) : Qubits m := fun _ => false

def Sym {m : ℕ} (F : BasisChoiceFrame m) : Prop :=
  (∀ b : Qubits m, ∃ σ : F.Basis ≃ F.Basis, ∀ a, F.projector (σ a) (zeroQ m) = F.projector a b) ∧
  (∃ τ : F.Basis ≃ F.Basis, ∀ a, F.projector (τ a) (zeroQ m) = (F.projector a (zeroQ m))ᵀ)

lemma kronAll_transpose {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    (kronAll A)ᵀ = kronAll (fun q => (A q)ᵀ) := by
  ext y z; simp [kronAll]

def flipY (s : GroundStateLearning.Axis × Bool) : GroundStateLearning.Axis × Bool :=
  match s with
  | (.Y, t) => (.Y, !t)
  | s => s

lemma flipY_invol : Function.Involutive flipY := by
  rintro ⟨ax, t⟩; cases ax <;> simp [flipY]

lemma pauliFam_flipY (s : GroundStateLearning.Axis × Bool) :
    pauliFam (flipY s) = (pauliFam s)ᵀ := by
  rcases s with ⟨ax, t⟩
  cases ax <;> cases t <;> ext i j <;> cases i <;> cases j <;>
    simp [flipY, pauliFam, GroundStateLearning.Axis.mat, pauliX, pauliY, pauliZ] <;> norm_num

lemma pauli_sym (m : ℕ) : Sym (pauliFrame m) := by
  constructor
  · intro b
    let f : GroundStateLearning.ShadowLabel m → GroundStateLearning.ShadowLabel m :=
      fun a j => ((a j).1, if b j then !(a j).2 else (a j).2)
    have hf : Function.Involutive f := by
      intro a; funext j; simp only [f]; cases b j <;> simp
    refine ⟨hf.toPerm f, fun a => ?_⟩
    have h1 := pauli_proj (m := m) (f a) (zeroQ m)
    have h2 := pauli_proj (m := m) a b
    change (pauliFrame m).projector (f a) (zeroQ m) = _
    rw [h1, h2]
    simp [f, zeroQ]
  · let f : GroundStateLearning.ShadowLabel m → GroundStateLearning.ShadowLabel m :=
      fun a j => flipY (a j)
    have hf : Function.Involutive f := by
      intro a; funext j; simp only [f]; exact flipY_invol _
    refine ⟨hf.toPerm f, fun a => ?_⟩
    have h1 := pauli_proj (m := m) (f a) (zeroQ m)
    have h2 := pauli_proj (m := m) a (zeroQ m)
    change (pauliFrame m).projector (f a) (zeroQ m) = _
    rw [h1, h2, kronAll_transpose]
    simp only [zeroQ, Bool.false_eq_true, if_false, f]
    congr 1
    funext q
    rw [← pauliFam_flipY]

lemma amt_transpose {a b : ℕ} (A : Space a) (B : Space b) :
    (appendMatrixTensor A B)ᵀ = appendMatrixTensor Aᵀ Bᵀ := by
  ext x y; rfl

lemma tensor_sym {a b : ℕ} (F : BasisChoiceFrame a) (G : BasisChoiceFrame b)
    (hF : Sym F) (hG : Sym G) : Sym (tensorFrame F G) := by
  constructor
  · intro x
    obtain ⟨σ1, h1⟩ := hF.1 (qubitsAppendEquiv a b x).1
    obtain ⟨σ2, h2⟩ := hG.1 (qubitsAppendEquiv a b x).2
    refine ⟨σ1.prodCongr σ2, fun u => ?_⟩
    show appendMatrixTensor (F.projector (σ1 u.1) (zeroQ a)) (G.projector (σ2 u.2) (zeroQ b)) = _
    rw [h1, h2]; rfl
  · obtain ⟨τ1, h1⟩ := hF.2
    obtain ⟨τ2, h2⟩ := hG.2
    refine ⟨τ1.prodCongr τ2, fun u => ?_⟩
    show appendMatrixTensor (F.projector (τ1 u.1) (zeroQ a)) (G.projector (τ2 u.2) (zeroQ b)) = _
    rw [h1, h2, ← amt_transpose]; rfl


lemma global_proj_gen {m : ℕ} [Fintype (Clifford.ProjectiveGroup m)] (v : Clifford.normalizer m)
    (b : Qubits m) :
    (globalFrame m).projector (Quotient.mk (Clifford.phaseSetoid m) v) b =
      ((v : Matrix.unitaryGroup (Qubits m) ℂ) : Space m)ᴴ * Matrix.single b b 1 *
        ((v : Matrix.unitaryGroup (Qubits m) ℂ) : Space m) := by
  show (Matrix.of fun x y => _) = _
  rw [rowProj_eq]
  set r := Clifford.representative (Quotient.mk (Clifford.phaseSetoid m) v)
  have hr : (Clifford.phaseSetoid m).r r v := Quotient.mk_out (s := Clifford.phaseSetoid m) _
  have hW := Matrix.mem_unitaryGroup_iff.mp r.val.2
  have hW' := Matrix.mem_unitaryGroup_iff'.mp r.val.2
  have hV := Matrix.mem_unitaryGroup_iff.mp v.val.2
  rw [Matrix.star_eq_conjTranspose] at hW hW' hV
  apply conj_cancel _ _ _ hW hW' hV
  intro X
  have := congrFun hr X
  simpa [conjSuperop] using this

lemma rel_mul_left {m : ℕ} (g U V : Clifford.normalizer m) (h : (Clifford.phaseSetoid m).r U V) :
    (Clifford.phaseSetoid m).r (g * U) (g * V) := by
  show conjSuperop _ = conjSuperop _
  have h' : ∀ X, conjSuperop (((U : Matrix.unitaryGroup (Qubits m) ℂ) : Space m)) X =
      conjSuperop (((V : Matrix.unitaryGroup (Qubits m) ℂ) : Space m)) X := fun X => congrFun h X
  funext X
  have := h' X
  simp only [conjSuperop] at this ⊢
  simp only [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul]
  calc _ = (g : Space m) * ((U : Space m) * X * (U : Space m)ᴴ) * (g : Space m)ᴴ := by
          simp only [mul_assoc]
    _ = (g : Space m) * ((V : Space m) * X * (V : Space m)ᴴ) * (g : Space m)ᴴ := by rw [this]
    _ = _ := by simp only [mul_assoc]

def xMat (t : Bool) : Matrix Bool Bool ℂ := if t then pauliX else 1

def tabX : Stabilizer.Pauli → Bool × Stabilizer.Pauli
  | .I => (false, .I)
  | .X => (false, .X)
  | .Y => (true, .Y)
  | .Z => (true, .Z)

lemma xMat_conj (t : Bool) (p : Stabilizer.Pauli) :
    xMat t * p.mat * (xMat t)ᴴ =
      (if (if t then tabX p else (false, p)).1 then (-1 : ℂ) else 1) •
        (if t then tabX p else (false, p)).2.mat := by
  cases t <;> cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [xMat, tabX, Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

lemma xMat_herm (t : Bool) : (xMat t)ᴴ = xMat t := by
  cases t <;> ext a b <;> cases a <;> cases b <;> simp [xMat, pauliX, Matrix.conjTranspose_apply]

lemma xMat_unitary (t : Bool) : xMat t * (xMat t)ᴴ = 1 := by
  cases t <;> ext a b <;> cases a <;> cases b <;>
    simp [xMat, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply]

def xV {m : ℕ} (b : Qubits m) : Space m := kronAll (fun q => xMat (b q))

lemma xV_unitary {m : ℕ} (b : Qubits m) : xV b ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, xV, kronAll_conjTranspose,
    kronAll_mul]
  simp only [xMat_unitary]
  exact kronAll_one

lemma xV_normalizer {m : ℕ} (b : Qubits m) :
    (⟨xV b, xV_unitary b⟩ : Matrix.unitaryGroup (Qubits m) ℂ) ∈ Clifford.normalizer m := by
  apply normalizer_of
  · intro P
    simp only [Matrix.star_eq_conjTranspose]
    exact conj_pauli_aux _ (fun q p => if b q then tabX p else (false, p))
      (fun q p => xMat_conj (b q) p) P
  · intro P
    simp only [Matrix.star_eq_conjTranspose]
    have := conj_pauli_aux _ (fun q p => if b q then tabX p else (false, p))
      (fun q p => xMat_conj (b q) p) P
    have hx : (xV b)ᴴ = xV b := by
      rw [xV, kronAll_conjTranspose]; simp only [xMat_herm]
    rw [hx]
    change ∃ P' : Stabilizer.PauliString m, xV b * P.toMatrix * (xV b)ᴴ = P'.toMatrix at this
    rw [hx] at this
    exact this

def xN {m : ℕ} (b : Qubits m) : Clifford.normalizer m := ⟨⟨xV b, xV_unitary b⟩, xV_normalizer b⟩

lemma xN_sq {m : ℕ} (b : Qubits m) : xN b * xN b = 1 := by
  apply Subtype.ext; apply Subtype.ext
  show xV b * xV b = 1
  have := xV_unitary b
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
  have hx : (xV b)ᴴ = xV b := by
    rw [xV, kronAll_conjTranspose]; simp only [xMat_herm]
  rw [hx] at this; exact this

lemma xV_single {m : ℕ} (b : Qubits m) :
    (xV b)ᴴ * Matrix.single (zeroQ m) (zeroQ m) 1 * xV b = Matrix.single b b 1 := by
  rw [xV, kronAll_conjTranspose, single_kron, single_kron, kronAll_mul, kronAll_mul]
  congr 1
  funext q
  cases h : b q <;> ext u v <;> cases u <;> cases v <;>
    simp [xMat, zeroQ, h, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply]


lemma proj_out {m : ℕ} [Fintype (Clifford.ProjectiveGroup m)] (a : Clifford.ProjectiveGroup m)
    (b : Qubits m) :
    (globalFrame m).projector a b =
      (((Clifford.representative a : Clifford.normalizer m) : Matrix.unitaryGroup (Qubits m) ℂ) :
        Space m)ᴴ * Matrix.single b b 1 *
        (((Clifford.representative a : Clifford.normalizer m) : Matrix.unitaryGroup (Qubits m) ℂ) :
        Space m) := by
  conv_lhs => rw [← Quotient.out_eq (s := Clifford.phaseSetoid m) a]
  exact global_proj_gen _ b

lemma global_sym1 {m : ℕ} [Fintype (Clifford.ProjectiveGroup m)] (b : Qubits m) :
    ∃ σ : (globalFrame m).Basis ≃ (globalFrame m).Basis,
      ∀ a, (globalFrame m).projector (σ a) (zeroQ m) = (globalFrame m).projector a b := by
  let f : Clifford.ProjectiveGroup m → Clifford.ProjectiveGroup m :=
    fun a => Quotient.mk (Clifford.phaseSetoid m) (xN b * Clifford.representative a)
  have hf : Function.Involutive f := by
    intro a
    show Quotient.mk _ _ = a
    conv_rhs => rw [← Quotient.out_eq (s := Clifford.phaseSetoid m) a]
    apply Quotient.sound
    have h1 := rel_mul_left (xN b) _ _
      (Quotient.mk_out (s := Clifford.phaseSetoid m) (xN b * Clifford.representative a))
    rw [← mul_assoc, xN_sq, one_mul] at h1
    exact h1
  refine ⟨hf.toPerm f, fun a => ?_⟩
  change (globalFrame m).projector (f a) (zeroQ m) = _
  rw [global_proj_gen]
  have h2 := proj_out (m := m) a b
  rw [h2]
  simp only [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul]
  rw [← xV_single b]
  show _ = _ * ((xV b)ᴴ * _ * xV b) * _
  simp only [mul_assoc]
  rfl

/-! entrywise conjugation -/

def cmat {m : ℕ} (A : Space m) : Space m := A.map (starRingEnd ℂ)

lemma cmat_mul {m : ℕ} (A B : Space m) : cmat (A * B) = cmat A * cmat B :=
  Matrix.map_mul (f := starRingEnd ℂ)

lemma cmat_cmat {m : ℕ} (A : Space m) : cmat (cmat A) = A := by
  ext i j; simp [cmat]

lemma cmat_one {m : ℕ} : cmat (1 : Space m) = 1 := by
  ext i j; simp [cmat, Matrix.one_apply]

lemma cmat_star {m : ℕ} (A : Space m) : cmat (star A) = star (cmat A) := by
  ext i j; simp [cmat, Matrix.star_apply]

lemma cmat_unitary {m : ℕ} (U : Matrix.unitaryGroup (Qubits m) ℂ) :
    cmat (U : Space m) ∈ Matrix.unitaryGroup (Qubits m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← cmat_star, ← cmat_mul,
    Matrix.mem_unitaryGroup_iff.mp U.2, cmat_one]

def cHom (m : ℕ) : Matrix.unitaryGroup (Qubits m) ℂ →* Matrix.unitaryGroup (Qubits m) ℂ where
  toFun U := ⟨cmat (U : Space m), cmat_unitary U⟩
  map_one' := by apply Subtype.ext; exact cmat_one
  map_mul' U V := by apply Subtype.ext; exact cmat_mul _ _

lemma cHom_invol {m : ℕ} (U : Matrix.unitaryGroup (Qubits m) ℂ) : cHom m (cHom m U) = U := by
  apply Subtype.ext; exact cmat_cmat _

lemma I_conj_pow (k : ℕ) : (starRingEnd ℂ) (Complex.I ^ k) = Complex.I ^ (3 * k) := by
  rw [map_pow, Complex.conj_I, pow_mul]
  congr 1
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring

lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

def tabC : Stabilizer.Pauli → Bool × Stabilizer.Pauli
  | .Y => (true, .Y)
  | p => (false, p)

lemma mat_conj (p : Stabilizer.Pauli) :
    p.mat.map (starRingEnd ℂ) = (if (tabC p).1 then (-1 : ℂ) else 1) • (tabC p).2.mat := by
  cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [tabC, Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply]

lemma cmat_pauli {m : ℕ} (P : Stabilizer.PauliString m) :
    ∃ P' : Stabilizer.PauliString m, cmat P.toMatrix = P'.toMatrix := by
  obtain ⟨e, he⟩ := sign_prod (fun q => (tabC (P.ops q)).1)
  refine ⟨⟨3 * P.phase + e, fun q => (tabC (P.ops q)).2⟩, ?_⟩
  have h1 : cmat (kronAll fun q => (P.ops q).mat) =
      kronAll fun q => (if (tabC (P.ops q)).1 then (-1 : ℂ) else 1) • (tabC (P.ops q)).2.mat := by
    ext y z
    simp only [cmat, Matrix.map_apply, kronAll, Matrix.of_apply, map_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← mat_conj]; rfl
  rw [toMatrix_eq, toMatrix_eq]
  have h2 : cmat (Complex.I ^ P.phase.val • kronAll fun q => (P.ops q).mat) =
      (starRingEnd ℂ) (Complex.I ^ P.phase.val) • cmat (kronAll fun q => (P.ops q).mat) := by
    ext y z; simp [cmat]
  rw [h2, h1, kronAll_smul, he, smul_smul, I_conj_pow, I_pow_val_add]
  congr 2
  rw [ZMod.val_mul, I_pow_mod]
  rfl

lemma pauliGroup_cHom {m : ℕ} : ∀ h ∈ pauliGroup m, cHom m h ∈ pauliGroup m := by
  intro h hh
  have : pauliGroup m ≤ (pauliGroup m).comap (cHom m) := by
    unfold pauliGroup
    rw [Subgroup.closure_le]
    rintro u ⟨P, hP⟩
    obtain ⟨P', hP'⟩ := cmat_pauli P
    apply Subgroup.subset_closure
    exact ⟨P', by show cmat (u : Space m) = _; rw [hP, hP']⟩
  exact this hh

lemma cHom_normalizer {m : ℕ} (W : Matrix.unitaryGroup (Qubits m) ℂ)
    (hW : W ∈ Clifford.normalizer m) : cHom m W ∈ Clifford.normalizer m := by
  unfold Clifford.normalizer at *
  rw [Subgroup.mem_normalizer_iff] at *
  intro h
  have key : cHom m W * h * (cHom m W)⁻¹ = cHom m (W * cHom m h * W⁻¹) := by
    rw [map_mul, map_mul, map_inv, cHom_invol]
  have iff1 : ∀ x, x ∈ pauliGroup m ↔ cHom m x ∈ pauliGroup m := fun x =>
    ⟨pauliGroup_cHom x, fun hx => by simpa [cHom_invol] using pauliGroup_cHom _ hx⟩
  rw [key, ← iff1, iff1 h]
  exact hW _


def cN {m : ℕ} (v : Clifford.normalizer m) : Clifford.normalizer m :=
  ⟨cHom m v, cHom_normalizer _ v.2⟩

lemma rel_c {m : ℕ} (U V : Clifford.normalizer m) (h : (Clifford.phaseSetoid m).r U V) :
    (Clifford.phaseSetoid m).r (cN U) (cN V) := by
  show conjSuperop _ = conjSuperop _
  have h' : ∀ X, conjSuperop (((U : Matrix.unitaryGroup (Qubits m) ℂ) : Space m)) X =
      conjSuperop (((V : Matrix.unitaryGroup (Qubits m) ℂ) : Space m)) X := fun X => congrFun h X
  funext X
  have e : ∀ W : Space m, conjSuperop (cmat W) X = cmat (conjSuperop W (cmat X)) := by
    intro W
    simp only [conjSuperop, cmat_mul, cmat_cmat, ← Matrix.star_eq_conjTranspose, cmat_star]
  show conjSuperop (cmat _) X = conjSuperop (cmat _) X
  rw [e, e, h']

lemma cN_invol {m : ℕ} (v : Clifford.normalizer m) : cN (cN v) = v := by
  apply Subtype.ext; exact cHom_invol _

lemma global_sym2 {m : ℕ} [Fintype (Clifford.ProjectiveGroup m)] :
    ∃ τ : (globalFrame m).Basis ≃ (globalFrame m).Basis,
      ∀ a, (globalFrame m).projector (τ a) (zeroQ m) =
        ((globalFrame m).projector a (zeroQ m))ᵀ := by
  let f : Clifford.ProjectiveGroup m → Clifford.ProjectiveGroup m :=
    fun a => Quotient.mk (Clifford.phaseSetoid m) (cN (Clifford.representative a))
  have hf : Function.Involutive f := by
    intro a
    show Quotient.mk _ _ = a
    conv_rhs => rw [← Quotient.out_eq (s := Clifford.phaseSetoid m) a]
    apply Quotient.sound
    have h1 := rel_c _ _
      (Quotient.mk_out (s := Clifford.phaseSetoid m) (cN (Clifford.representative a)))
    rw [cN_invol] at h1
    exact h1
  refine ⟨hf.toPerm f, fun a => ?_⟩
  change (globalFrame m).projector (f a) (zeroQ m) = _
  rw [global_proj_gen]
  have h2 := proj_out (m := m) a (zeroQ m)
  rw [h2, ← rowProj_eq, ← rowProj_eq]
  ext x y
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  show (starRingEnd ℂ) (cmat _ _ _) * cmat _ _ _ = _
  simp [cmat, mul_comm]

lemma global_sym (m : ℕ) [Fintype (Clifford.ProjectiveGroup m)] : Sym (globalFrame m) :=
  ⟨fun b => global_sym1 b, global_sym2⟩

lemma paper_sym {m : ℕ} {F : BasisChoiceFrame m} (hF : PaperFrame F) : Sym F := by
  have hC : ∀ {m : ℕ} {F : BasisChoiceFrame m}, CliffordBlocks F → Sym F := by
    intro m F h
    induction h with
    | empty => exact pauli_sym 0
    | global m => exact global_sym m
    | blocks _ _ ih1 ih2 => exact tensor_sym _ _ ih1 ih2
  cases hF with
  | pauli => exact pauli_sym _
  | clifford h => exact hC h


lemma kraus_lin {n : ℕ} (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) (X : Space n)
    (y z : Qubits n) :
    E X y z = ∑ k, ∑ l, X k l * E (Matrix.single k l 1) y z := by
  obtain ⟨r, K, _, hK⟩ := hE
  simp only [hK, krausApply, Matrix.sum_apply]
  have hs : ∀ j k l, (K j * Matrix.single k l (1 : ℂ) * (K j)ᴴ) y z =
      K j y k * star (K j z l) := by
    intro j k l
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [hs]
  have hl : ∀ j, (K j * X * (K j)ᴴ) y z = ∑ l, ∑ k, K j y k * X k l * star (K j z l) := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  simp only [hl, Finset.mul_sum]
  rw [sum_comm3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

lemma choi_trace {n : ℕ} (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) (A B : Space n) :
    (appendMatrixTensor A B * processChoiState E).trace =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) * (B * E Aᵀ).trace := by
  have lhs : (appendMatrixTensor A B * processChoiState E).trace =
      ∑ x : Qubits n × Qubits n, ∑ y : Qubits n × Qubits n,
        A x.1 y.1 * B x.2 y.2 * (((2 : ℂ) ^ n)⁻¹ * E (Matrix.single y.1 x.1 1) y.2 x.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← (qubitsAppendEquiv n n).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (qubitsAppendEquiv n n).sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [amt_apply]
    simp [processChoiState, processChoi]
  have rhs : (B * E Aᵀ).trace = ∑ x2, ∑ y2, ∑ k, ∑ l,
      B x2 y2 * (A l k * E (Matrix.single k l 1) y2 x2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => ?_
    rw [kraus_lin E hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [lhs, rhs]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    (Finset.sum_comm)).trans ?_
  refine (sum_comm3 _).trans ?_
  refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun x1 _ => ?_
  push_cast
  ring


lemma key_sum {n : ℕ} (F : BasisChoiceFrame n) (hF : Sym F) (k : Space n → Space (n + n)) :
    ∑ b : Qubits n, ∑ a : F.Basis, (((2 : ℝ) ^ n)⁻¹ : ℂ) • k (F.projector a b)ᵀ =
      ∑ a : F.Basis, k (F.projector a (zeroQ n)) := by
  obtain ⟨hσ, τ, hτ⟩ := hF
  have h1 : ∀ b, ∑ a : F.Basis, k (F.projector a b)ᵀ = ∑ a : F.Basis, k (F.projector a (zeroQ n)) := by
    intro b
    obtain ⟨σ, hσ'⟩ := hσ b
    calc ∑ a, k (F.projector a b)ᵀ = ∑ a, k (F.projector (σ a) (zeroQ n))ᵀ := by
          simp only [hσ']
      _ = ∑ a, k (F.projector a (zeroQ n))ᵀ := σ.sum_comp (fun a => k (F.projector a (zeroQ n))ᵀ)
      _ = ∑ a, k (F.projector (τ a) (zeroQ n)) := by simp only [hτ]
      _ = ∑ a, k (F.projector a (zeroQ n)) := τ.sum_comp (fun a => k (F.projector a (zeroQ n)))
  simp only [← Finset.smul_sum, h1]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hc : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hc]
  push_cast
  rw [inv_mul_cancel₀ (by simp), one_smul]

end P66Aux

open P66Aux in
theorem solution (n : ℕ) (hn : 0 < n) (F : BasisChoiceFrame n)
    (hF : PaperFrame F) (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) :
    twoSidedReconstruction F E = ancillaReconstruction F E := by
  have hS := paper_sym hF
  unfold twoSidedReconstruction ancillaReconstruction
  congr 1
  -- ancilla side: rewrite coefficients
  have hcoef : ∀ a c b d, (effectProb (appendMatrixTensor (F.projector a b) (F.projector c d))
      (processChoiState E) : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * (effectProb (F.projector c d) (E (F.projector a b)ᵀ) : ℂ) := by
    intro a c b d
    rw [effectProb, choi_trace E hE, Complex.re_ofReal_mul, effectProb]
    push_cast; ring
  simp only [hcoef]
  set k : F.Basis → Qubits n → Space n → Space (n + n) := fun c d A =>
    (effectProb (F.projector c d) (E A) : ℂ) •
      appendMatrixTensor (frameInverse F Aᵀ) (frameInverse F (F.projector c d)) with hk
  have hanc : ∀ a c b d,
      ((((2 : ℝ) ^ n)⁻¹ : ℂ) * (effectProb (F.projector c d) (E (F.projector a b)ᵀ) : ℂ)) •
        appendMatrixTensor (frameInverse F (F.projector a b)) (frameInverse F (F.projector c d)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) • k c d (F.projector a b)ᵀ := by
    intro a c b d
    simp only [hk, Matrix.transpose_transpose, smul_smul]
  simp only [hanc]
  -- reorder: twoSided Σ a Σ c Σ d ; ancilla Σ a Σ c Σ b Σ d
  symm
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_comm).trans ?_
  refine (sum_comm3 _).trans ?_
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_comm).trans ?_
  simp only [key_sum F hS]
  exact (sum_comm3 (fun a c d => k c d (F.projector a (zeroQ n)))).symm
