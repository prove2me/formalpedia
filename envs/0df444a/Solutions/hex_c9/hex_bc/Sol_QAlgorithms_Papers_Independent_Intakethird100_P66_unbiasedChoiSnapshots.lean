-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P66.unbiasedChoiSnapshots
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:38:08.140122+00:00
-- url     : https://prove2.me/submissions/9a61cceb-d37f-40df-846b-4fb804bcb788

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


lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℂ) :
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

end P66Aux

open P66Aux in
theorem solution (n : ℕ) (hn : 0 < n) (F : BasisChoiceFrame (n + n))
    (hF : PaperFrame F) (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) :
    meanChoiSnapshot F E = processChoi E := by
  obtain ⟨hH, hS⟩ := paper_ok hF
  have hinj := channel_injective F hH hS
  have hρ : (processChoiState E)ᴴ = processChoiState E := by
    unfold processChoiState
    rw [Matrix.conjTranspose_smul, choi_herm E hE]
    congr 1
    simp
  have hM : basisMeasurementChannel F (processChoiState E) =
      ∑ s : F.Basis × Qubits (n + n),
        ((basisBornWeight F (processChoiState E) s : ℝ) : ℂ) • F.projector s.1 s.2 := by
    rw [channel_trace_form, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, basisBornWeight, effectProb]
    push_cast
    rw [trace_real _ _ (hH _ _) hρ]
  have hinv : frameInverse F (basisMeasurementChannel F (processChoiState E)) =
      processChoiState E := by
    unfold frameInverse
    rw [dif_pos hinj]
    exact (LinearEquiv.ofBijective (basisMeasurementChannel F)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).symm_apply_apply _
  have step : meanChoiSnapshot F E = ((2 : ℂ) ^ n) •
      frameInverse F (∑ s : F.Basis × Qubits (n + n),
        ((basisBornWeight F (processChoiState E) s : ℝ) : ℂ) • F.projector s.1 s.2) := by
    unfold meanChoiSnapshot choiSnapshot frameSnapshot
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_comm]
  rw [step, ← hM, hinv, processChoiState, smul_smul, mul_inv_cancel₀ (by simp), one_smul]
