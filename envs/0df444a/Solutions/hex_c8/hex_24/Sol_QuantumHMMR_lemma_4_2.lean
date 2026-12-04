-- Prove2me | solution 1 for QuantumHMMR.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:23:38.242936+00:00
-- url     : https://prove2.me/submissions/46dc716d-f51e-49aa-81ba-508503868db0

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ee.hex_ec.Def_QAlgorithms_Defs_ProjectiveCliffords
import Definitions.hex_72.hex_d8.Def_QAlgorithms_Papers_Independent_Extend50_P45
import Definitions.hex_47.hex_49.Def_QuantumHMMR_rotZ
import Definitions.hex_16.hex_3d.Def_QuantumHMMR_stabDim
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_2f.hex_77.Def_QuantumHMMR_IsCliffordGenSet
import Definitions.hex_37.hex_cf.Def_QuantumHMMR_momentRep
import Definitions.hex_fd.hex_e7.Def_QuantumHMMR_xiLaw
import Definitions.hex_91.hex_8a.Def_QuantumHMMR_stepLaw
import Definitions.hex_ce.hex_9c.Def_QuantumHMMR_IsGapPair
import Theorems.hex_f3.hex_ab.Thm_QuantumHMMR_eq_20
import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
import Definitions.hex_de.hex_73.Def_QuantumHMMR_Dt
import Theorems.hex_33.hex_b1.Thm_ConstGapCircuits_brickwork_clifford_gap
import Theorems.hex_a5.hex_4f.Thm_ConstGapCircuits_main_spectral_gaps
import Theorems.hex_34.hex_85.Thm_QAlgorithms_Papers_Independent_Extend50_P30_commutantDimension

section
open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Papers.Independent.Extend50.P45 Matrix

namespace QuantumHMMR.Dev.Eq20

/-! ### embedOp is a star homomorphism -/

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma embedOp_smul {k n : ℕ} (r : ℂ) (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (r • A) w = r • embedOp A w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-! ### Pauli words -/

abbrev Lab (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

def letter (a b : ZMod 2) : Pauli :=
  if a = 0 then (if b = 0 then Pauli.I else Pauli.Z) else (if b = 0 then Pauli.X else Pauli.Y)

noncomputable def W {n : ℕ} (x : Lab n) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliOps fun i => letter (x.1 i) (x.2 i)

lemma pauliOps_apply {n : ℕ} (o : Fin n → Pauli) (y z : Qubits n) :
    pauliOps o y z = ∏ q, (o q).mat (y q) (z q) := by
  simp [pauliOps, PauliString.toMatrix]

lemma toMatrix_eq {n : ℕ} (P : PauliString n) :
    P.toMatrix = Complex.I ^ P.phase.val • pauliOps P.ops := by
  ext y z
  rw [Matrix.smul_apply, pauliOps_apply]
  simp [PauliString.toMatrix]

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

def sgn (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

noncomputable def k1 (a b : ZMod 2) : ℂ := if a ≠ 0 ∧ b ≠ 0 then Complex.I else 1

lemma z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 s with rfl | rfl <;> rcases z2 t with rfl | rfl <;> simp [sgn, h11]

lemma k1_ne (a b : ZMod 2) : k1 a b ≠ 0 := by
  unfold k1; split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

lemma letter_apply (a b : ZMod 2) (s t : Bool) :
    (letter a b).mat s t = if bz s = bz t + a then k1 a b * sgn (b * bz t) else 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> cases s <;> cases t <;>
    simp [letter, bz, k1, sgn, Pauli.mat, pauliX, pauliY, pauliZ, h11]

def shift {n : ℕ} (a : Fin n → ZMod 2) (z : Qubits n) : Qubits n :=
  fun q => if a q = 0 then z q else !(z q)

lemma bz_shift {n : ℕ} (a : Fin n → ZMod 2) (z : Qubits n) (q : Fin n) :
    bz (shift a z q) = bz (z q) + a q := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 (a q) with h | h <;> cases hz : z q <;> simp [shift, bz, h, hz, h11]

lemma bz_inj : Function.Injective bz := by
  intro s t h
  cases s <;> cases t <;> simp [bz] at h ⊢

lemma cond_iff {n : ℕ} (a : Fin n → ZMod 2) (y z : Qubits n) :
    (∀ q, bz (y q) = bz (z q) + a q) ↔ y = shift a z := by
  constructor
  · intro h
    funext q
    apply bz_inj
    rw [bz_shift, h]
  · rintro rfl q
    rw [bz_shift]

noncomputable def kap {n : ℕ} (x : Lab n) : ℂ := ∏ q, k1 (x.1 q) (x.2 q)

noncomputable def chi {n : ℕ} (b : Fin n → ZMod 2) (z : Qubits n) : ℂ := ∏ q, sgn (b q * bz (z q))

lemma W_apply {n : ℕ} (x : Lab n) (y z : Qubits n) :
    W x y z = if y = shift x.1 z then kap x * chi x.2 z else 0 := by
  unfold W kap chi
  rw [pauliOps_apply]
  simp only [letter_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const]
  rw [Finset.prod_mul_distrib]
  exact if_congr (cond_iff x.1 y z) rfl rfl

lemma kap_ne {n : ℕ} (x : Lab n) : kap x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => k1_ne _ _

noncomputable def cc {n : ℕ} (x y : Lab n) : ℂ :=
  kap x * kap y * (∏ q, sgn (x.2 q * y.1 q)) / kap (x + y)

lemma W_mul {n : ℕ} (x y : Lab n) : W x * W y = cc x y • W (x + y) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (shift y.1 k)]
  · rw [Matrix.smul_apply, W_apply, W_apply, W_apply, if_pos rfl]
    have hs : shift x.1 (shift y.1 k) = shift (x + y).1 k := by
      rw [← cond_iff]
      intro q
      rw [bz_shift, bz_shift, Prod.fst_add, Pi.add_apply]
      ring
    rw [hs]
    split_ifs with h
    · have hchi : chi x.2 (shift y.1 k) = chi x.2 k * ∏ q, sgn (x.2 q * y.1 q) := by
        unfold chi
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [bz_shift, mul_add, sgn_add]
      have hadd : chi (x + y).2 k = chi x.2 k * chi y.2 k := by
        unfold chi
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Prod.snd_add, Pi.add_apply, add_mul, sgn_add]
      rw [hchi, smul_eq_mul, hadd, cc]
      field_simp [kap_ne (x + y)]
    · simp
  · intro j _ hj
    rw [W_apply y, if_neg hj, mul_zero]
  · simp

lemma W_zero {n : ℕ} : W (0 : Lab n) = 1 := by
  ext y z
  have hs : shift (0 : Lab n).1 z = z := by funext q; simp [shift]
  have hk : kap (0 : Lab n) = 1 := by simp [kap, k1]
  have hc : chi (0 : Lab n).2 z = 1 := by simp [chi, sgn]
  rw [W_apply, hs, hk, hc, Matrix.one_apply, one_mul]

lemma lab_add_self {n : ℕ} (x : Lab n) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext q <;> simp [h]

lemma W_sq {n : ℕ} (x : Lab n) : W x * W x = 1 := by
  rw [W_mul, lab_add_self, W_zero]
  have : cc x x = 1 := by
    have hk : kap (x + x) = 1 := by rw [lab_add_self]; simp [kap, k1]
    unfold cc
    rw [hk, div_one]
    unfold kap
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    rcases z2 (x.1 q) with h | h <;> rcases z2 (x.2 q) with h' | h' <;> simp [k1, sgn, h, h']
  rw [this, one_smul]

lemma pauli_herm (p : Pauli) (s t : Bool) : star (p.mat t s) = p.mat s t := by
  cases p <;> cases s <;> cases t <;> simp [Pauli.mat, pauliX, pauliY, pauliZ]

lemma pauliOps_star {n : ℕ} (o : Fin n → Pauli) : star (pauliOps o) = pauliOps o := by
  ext y z
  rw [Matrix.star_apply, pauliOps_apply, pauliOps_apply, star_prod]
  exact Finset.prod_congr rfl fun q _ => pauli_herm _ _ _

lemma letters_surj {n : ℕ} (o : Fin n → Pauli) : ∃ x : Lab n, pauliOps o = W x := by
  have : ∀ p : Pauli, ∃ ab : ZMod 2 × ZMod 2, letter ab.1 ab.2 = p := by
    intro p
    cases p
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(1, 0), rfl⟩
    · exact ⟨(1, 1), rfl⟩
    · exact ⟨(0, 1), rfl⟩
  choose f hf using fun q => this (o q)
  refine ⟨(fun q => (f q).1, fun q => (f q).2), ?_⟩
  unfold W
  congr 1
  funext q
  exact (hf q).symm

/-! ### Stabilizer labels form a subspace -/

/-! ### Clause 1 -/

/-! ### Clause 3 -/

/-! ### The Pauli group -/

/-! ### Clause 2 -/

/-! ### Clause 4 -/

lemma nextWire_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextWire i ≠ i := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  unfold nextWire at this
  split_ifs at this with h1
  · simp at this
  · simp at this; omega

end QuantumHMMR.Dev.Eq20

namespace QuantumHMMR

open QuantumHMMR.Dev.Eq20

end QuantumHMMR

end

section
/-! Shared moment-operator algebra for `QuantumHMMR`. -/

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.Mom

abbrev Idx (n t : ℕ) := (Fin t → Qubits n) × (Fin t → Qubits n)

variable {n t : ℕ}

instance : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))

/-! ### The representation `U ↦ U^{⊗t} ⊗ Ū^{⊗t}` -/

lemma qtp_mul (U V : QMat n) :
    qubitTensorPower t (U * V) = qubitTensorPower t U * qubitTensorPower t V := by
  ext x y
  simp only [qubitTensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

lemma momentRep_mul (U V : QMat n) :
    momentRep t (U * V) = momentRep t U * momentRep t V := by
  ext x y
  simp only [momentRep, Matrix.of_apply, Matrix.mul_apply, qtp_mul, map_sum, map_mul]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma qtp_one : qubitTensorPower (n := n) t 1 = 1 := by
  ext x y
  simp only [qubitTensorPower]
  by_cases h : x = y
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

lemma momentRep_one : momentRep (n := n) t 1 = 1 := by
  ext x y
  simp only [momentRep, Matrix.of_apply, qtp_one, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2]

lemma momentRep_conjTranspose (U : QMat n) : momentRep t Uᴴ = (momentRep t U)ᴴ := by
  ext x y
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, Matrix.conjTranspose_apply,
    map_prod, star_mul', RCLike.star_def, Complex.conj_conj]

lemma momentRep_smul (c : ℂ) (hc : c * conj c = 1) (U : QMat n) :
    momentRep t (c • U) = momentRep t U := by
  ext x y
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_pow]
  have h : c ^ (Finset.univ : Finset (Fin t)).card * (conj c) ^ (Finset.univ : Finset (Fin t)).card
      = 1 := by rw [← mul_pow, hc, one_pow]
  linear_combination ((∏ j, U (x.1 j) (y.1 j)) * conj (∏ j, U (x.2 j) (y.2 j))) * h

lemma continuous_momentRep_apply (x y : Idx n t) :
    Continuous fun U : QMat n => momentRep t U x y := by
  simp only [momentRep, qubitTensorPower, Matrix.of_apply]
  refine (continuous_finsetProd _ fun j _ => ?_).mul
    (Complex.continuous_conj.comp (continuous_finsetProd _ fun j _ => ?_))
  all_goals exact (continuous_apply _).comp (continuous_apply _)

lemma norm_momentRep_apply_le {U : QMat n} (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (x y : Idx n t) : ‖momentRep t U x y‖ ≤ 1 := by
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, norm_mul, RCLike.norm_conj, norm_prod]
  have h : ∀ a b : Fin t → Qubits n, (∏ j, ‖U (a j) (b j)‖) ≤ 1 := fun a b =>
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => entry_norm_bound_of_unitary hU _ _
  exact mul_le_one₀ (h _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (h _ _)

/-! ### Laws supported on unitaries -/

/-- A probability law on matrices that is almost surely unitary. -/
def Good (μ : Measure (QMat n)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ U ∂μ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ

lemma Good.integrable {μ : Measure (QMat n)} (h : Good μ) (x y : Idx n t) :
    Integrable (fun U => momentRep t U x y) μ := by
  have := h.1
  refine Integrable.of_bound (continuous_momentRep_apply x y).aestronglyMeasurable 1 ?_
  filter_upwards [h.2] with U hU
  exact norm_momentRep_apply_le hU x y

lemma moment_apply (μ : Measure (QMat n)) (x y : Idx n t) :
    balancedUnitaryMoment μ t x y = ∫ U, momentRep t U x y ∂μ := rfl

/-- If every sample fixes `B` from the left then so does the moment operator. -/
lemma moment_mul_of_ae {μ : Measure (QMat n)} (h : Good μ) (B : Matrix (Idx n t) (Idx n t) ℂ)
    (hB : ∀ᵐ U ∂μ, momentRep t U * B = B) : balancedUnitaryMoment μ t * B = B := by
  have := h.1
  ext x y
  have h1 : (balancedUnitaryMoment μ t * B) x y = ∫ U, (momentRep t U * B) x y ∂μ := by
    simp only [Matrix.mul_apply, moment_apply]
    rw [integral_finsetSum _ fun z _ => (h.integrable x z).mul_const _]
    simp only [integral_mul_const]
  rw [h1, integral_congr_ae (g := fun _ => B x y)]
  · simp
  · filter_upwards [hB] with U hU
    rw [hU]

/-- Invariance under samples and their adjoints makes the moment a Hermitian projection. -/
lemma proj_of_invariant {μ : Measure (QMat n)} (h : Good μ)
    (h1 : ∀ᵐ U ∂μ, momentRep t U * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t)
    (h2 : ∀ᵐ U ∂μ, momentRep t Uᴴ * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t) :
    (balancedUnitaryMoment μ t).IsHermitian ∧
      balancedUnitaryMoment μ t * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t := by
  refine ⟨?_, moment_mul_of_ae h _ h1⟩
  set P := balancedUnitaryMoment μ t with hP
  have := h.1
  have key : Pᴴ * P = P := by
    ext x y
    have e : ∀ z, Pᴴ x z = ∫ U, momentRep t Uᴴ x z ∂μ := by
      intro z
      rw [Matrix.conjTranspose_apply, hP, moment_apply, RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [momentRep_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
    have hi : ∀ z, Integrable (fun U => momentRep t Uᴴ x z) μ := by
      intro z
      have e2 : (fun U : QMat n => momentRep t Uᴴ x z) = fun U => conj (momentRep t U z x) := by
        funext U
        simp only [momentRep_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [e2]
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (h.integrable z x)
    have h3 : (Pᴴ * P) x y = ∫ U, (momentRep t Uᴴ * P) x y ∂μ := by
      simp only [Matrix.mul_apply, e]
      rw [integral_finsetSum _ fun z _ => (hi z).mul_const _]
      simp only [integral_mul_const]
    rw [h3, integral_congr_ae (g := fun _ => P x y)]
    · simp
    · filter_upwards [h2] with U hU
      rw [hU]
  have key' : Pᴴ * P = Pᴴ := by
    have := congrArg Matrix.conjTranspose key
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
  exact key'.symm.trans key

/-! ### The Haar law -/

/-- Reindexing a `2^n`-dimensional unitary into qubit coordinates. -/
def toQ (n : ℕ) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : QMat n :=
  (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix (bitsEquivFin n) (bitsEquivFin n)

lemma continuous_toQ : Continuous (toQ n) :=
  continuous_subtype_val.matrix_submatrix _ _

lemma toQ_mem (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    toQ n U ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, toQ, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2]
  exact Matrix.submatrix_one_equiv _

lemma toQ_mul (U V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    toQ n (U * V) = toQ n U * toQ n V := by
  rw [toQ, toQ, toQ, Matrix.submatrix_mul_equiv]
  rfl

lemma exists_toQ {W : QMat n} (hW : W ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ∃ W' : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ, toQ n W' = W := by
  have hm : W.submatrix (bitsEquivFin n).symm (bitsEquivFin n).symm
      ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hW]
    exact Matrix.submatrix_one_equiv _
  refine ⟨⟨_, hm⟩, ?_⟩
  ext x y
  simp [toQ]

lemma haarLaw_eq : haarLaw n = Measure.map (toQ n) (Schur.unitaryHaar (2 ^ n)) := rfl

instance (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) :=
  ⟨MeasureTheory.Measure.haarMeasure_self⟩

instance (d : ℕ) : (Schur.unitaryHaar d).IsMulLeftInvariant := by
  unfold Schur.unitaryHaar
  infer_instance

lemma good_haar : Good (haarLaw n) := by
  rw [haarLaw_eq]
  refine ⟨Measure.isProbabilityMeasure_map continuous_toQ.measurable.aemeasurable, ?_⟩
  have hcl : IsClosed {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} := by
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  rw [ae_map_iff continuous_toQ.measurable.aemeasurable hcl.measurableSet]
  exact Filter.Eventually.of_forall toQ_mem

lemma haar_moment_apply (x y : Idx n t) :
    balancedUnitaryMoment (haarLaw n) t x y
      = ∫ U, momentRep t (toQ n U) x y ∂Schur.unitaryHaar (2 ^ n) := by
  rw [moment_apply, haarLaw_eq, integral_map continuous_toQ.measurable.aemeasurable
    (continuous_momentRep_apply x y).aestronglyMeasurable]

lemma momentRep_mul_haar {W : QMat n} (hW : W ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    momentRep t W * balancedUnitaryMoment (haarLaw n) t = balancedUnitaryMoment (haarLaw n) t := by
  obtain ⟨W', rfl⟩ := exists_toQ hW
  ext x y
  have hi : ∀ z, Integrable (fun U => momentRep t (toQ n U) z y) (Schur.unitaryHaar (2 ^ n)) := by
    intro z
    refine Integrable.of_bound
      ((continuous_momentRep_apply z y).comp continuous_toQ).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun U => norm_momentRep_apply_le (toQ_mem U) _ _
  rw [Matrix.mul_apply]
  simp only [haar_moment_apply]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun z _ => (hi z).const_mul _]
  rw [← integral_mul_left_eq_self (μ := Schur.unitaryHaar (2 ^ n))
    (fun U => momentRep t (toQ n U) x y) W']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [toQ_mul, momentRep_mul, Matrix.mul_apply]

lemma haar_proj : (balancedUnitaryMoment (haarLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (haarLaw n) t * balancedUnitaryMoment (haarLaw n) t
      = balancedUnitaryMoment (haarLaw n) t := by
  refine proj_of_invariant good_haar ?_ ?_
  · filter_upwards [(good_haar (n := n)).2] with U hU
    exact momentRep_mul_haar hU
  · filter_upwards [(good_haar (n := n)).2] with U hU
    exact momentRep_mul_haar (Unitary.star_mem hU)

lemma moment_mul_haar {μ : Measure (QMat n)} (h : Good μ) :
    balancedUnitaryMoment μ t * balancedUnitaryMoment (haarLaw n) t
      = balancedUnitaryMoment (haarLaw n) t := by
  refine moment_mul_of_ae h _ ?_
  filter_upwards [h.2] with U hU
  exact momentRep_mul_haar hU

/-! ### Global phases -/

lemma phase_of_mk_eq {U V : Clifford.normalizer n}
    (h : Quotient.mk (Clifford.phaseSetoid n) U = Quotient.mk (Clifford.phaseSetoid n) V) :
    ∃ c : ℂ, c * conj c = 1 ∧ (U.val : QMat n) = c • (V.val : QMat n) := by
  have h' := Quotient.exact h
  set A : QMat n := (U.val : QMat n) with hA
  set B : QMat n := (V.val : QMat n) with hB
  have hr : ∀ ρ : QMat n, A * ρ * Aᴴ = B * ρ * Bᴴ := fun ρ => congrFun h' ρ
  have hA1 : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp U.val.2
  have hB1 : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp V.val.2
  have hB2 : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.val.2
  have hcomm : ∀ ρ : QMat n, (Bᴴ * A) * ρ = ρ * (Bᴴ * A) := by
    intro ρ
    have e := congrArg (fun X => Bᴴ * X * A) (hr ρ)
    simp only [Matrix.mul_assoc] at e
    rw [hA1, Matrix.mul_one, ← Matrix.mul_assoc Bᴴ B, hB1, Matrix.one_mul] at e
    rw [Matrix.mul_assoc]
    exact e
  obtain ⟨c, hc⟩ : Bᴴ * A ∈ Set.range (Matrix.scalar (Qubits n)) :=
    Matrix.mem_range_scalar_of_commute_single fun i j _ => (hcomm _).symm
  have hAc : A = c • B := by
    have e : B * (Bᴴ * A) = A := by rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
    rw [← hc] at e
    rw [← e, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, ?_, hAc⟩
  rw [hAc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB1] at hA1
  have := congrFun (congrFun hA1 (fun _ => false)) (fun _ => false)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.star_def] at this
  rw [mul_comm]; exact this

lemma momentRep_eq_of_mk_eq {U V : Clifford.normalizer n}
    (h : Quotient.mk (Clifford.phaseSetoid n) U = Quotient.mk (Clifford.phaseSetoid n) V) :
    momentRep t (U.val : QMat n) = momentRep t (V.val : QMat n) := by
  obtain ⟨c, hc, e⟩ := phase_of_mk_eq h
  rw [e, momentRep_smul c hc]

lemma mk_representative (q : Clifford.ProjectiveGroup n) :
    Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative q) = q := Quotient.out_eq q

/-! ### The global Clifford law -/

section Cliff

variable [Fintype (Clifford.ProjectiveGroup n)]

lemma cliffordLaw_eq : cliffordLaw n = ∑ C : Clifford.ProjectiveGroup n,
    ((Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞))⁻¹ •
      Measure.dirac ((Clifford.representative C).val.val) := by
  unfold cliffordLaw
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Clifford.uniformGlobalEnsemble, PMF.uniformOfFintype_apply]

lemma card_ne_zero' : (Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞) ≠ 0 := by
  have : Nonempty (Clifford.ProjectiveGroup n) := Clifford.projectiveNonempty n
  exact_mod_cast Fintype.card_ne_zero

lemma good_clifford : Good (cliffordLaw n) := by
  rw [cliffordLaw_eq]
  constructor
  · constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel card_ne_zero' (ENNReal.natCast_ne_top _)
  · rw [ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp [(Clifford.representative C).val.2]

lemma clifford_moment :
    balancedUnitaryMoment (cliffordLaw n) t
      = ((Fintype.card (Clifford.ProjectiveGroup n) : ℂ))⁻¹ •
        ∑ C : Clifford.ProjectiveGroup n, momentRep t ((Clifford.representative C).val.val) := by
  ext x y
  have hfin : ((Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr card_ne_zero'
  rw [moment_apply, cliffordLaw_eq, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, Matrix.smul_apply, Matrix.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  · intro C _
    exact (integrable_dirac (by simp)).smul_measure hfin

lemma momentRep_mul_clifford (W : Clifford.normalizer n) :
    momentRep t (W.val : QMat n) * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  rw [clifford_moment, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  let σ : Clifford.ProjectiveGroup n → Clifford.ProjectiveGroup n :=
    fun q => Quotient.mk (Clifford.phaseSetoid n) (W * Clifford.representative q)
  have hinj : Function.Injective σ := by
    intro a b hab
    have h' := Quotient.exact hab
    have : Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative a)
        = Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative b) := by
      apply Quotient.sound
      show conjSuperop _ = conjSuperop _
      funext ρ
      have e := congrFun h' ρ
      simp only [conjSuperop, Subgroup.coe_mul, Submonoid.coe_mul,
        Matrix.conjTranspose_mul] at e ⊢
      have hW : (W.val : QMat n)ᴴ * (W.val : QMat n) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp W.val.2
      have e2 := congrArg (fun X => (W.val : QMat n)ᴴ * X * (W.val : QMat n)) e
      simp only [Matrix.mul_assoc] at e2
      simp only [hW, Matrix.mul_one] at e2
      simp only [← Matrix.mul_assoc, hW, Matrix.one_mul] at e2
      exact e2
    rwa [mk_representative, mk_representative] at this
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
  refine Fintype.sum_bijective σ hbij _ _ fun q => ?_
  have e : momentRep t ((Clifford.representative (σ q)).val.val)
      = momentRep t ((W * Clifford.representative q).val.val) :=
    momentRep_eq_of_mk_eq (mk_representative _)
  rw [e, Subgroup.coe_mul, Submonoid.coe_mul, momentRep_mul]

lemma clifford_proj : (balancedUnitaryMoment (cliffordLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (cliffordLaw n) t * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  have hae : ∀ᵐ U ∂cliffordLaw n, ∃ W : Clifford.normalizer n, (W.val : QMat n) = U := by
    rw [cliffordLaw_eq, ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp
  refine proj_of_invariant good_clifford ?_ ?_
  · filter_upwards [hae] with U hU
    obtain ⟨W, rfl⟩ := hU
    exact momentRep_mul_clifford W
  · filter_upwards [hae] with U hU
    obtain ⟨W, rfl⟩ := hU
    exact momentRep_mul_clifford W⁻¹

end Cliff

/-! ### The insertion law -/

def rot (n : ℕ) (φ : ℝ) : QMat n := firstWireLift n (rotZ φ)

lemma rot_eq (hn : 0 < n) (φ : ℝ) : rot n φ = Matrix.diagonal fun x =>
    Complex.exp ((if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * φ * Complex.I) := by
  ext x y
  simp only [rot, firstWireLift, dif_pos hn, rotZ]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    split <;> congr 1 <;> ring
  · rw [Matrix.diagonal_apply_ne _ hxy]
    split
    · rename_i h
      refine Matrix.diagonal_apply_ne _ fun h0 => hxy ?_
      funext q
      by_cases hq : q.val = 0
      · have : q = ⟨0, hn⟩ := Fin.ext hq
        rw [this]; exact congrFun h0 0
      · exact h q hq
    · rfl

lemma rot_add (hn : 0 < n) (φ ψ : ℝ) : rot n (φ + ψ) = rot n φ * rot n ψ := by
  rw [rot_eq hn, rot_eq hn, rot_eq hn, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot_zero (hn : 0 < n) : rot n 0 = 1 := by
  rw [rot_eq hn]
  simp

lemma rot_periodic (hn : 0 < n) : Function.Periodic (rot n) (2 * Real.pi) := by
  intro φ
  rw [rot_add hn]
  have : rot n (2 * Real.pi) = 1 := by
    rw [rot_eq hn, ← Matrix.diagonal_one]
    congr 1
    funext x
    split
    · have : (-1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · have : (1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
  rw [this, Matrix.mul_one]

lemma rot_conjTranspose (hn : 0 < n) (φ : ℝ) : (rot n φ)ᴴ = rot n (-φ) := by
  rw [rot_eq hn, rot_eq hn, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  split <;> simp

lemma rot_mem (hn : 0 < n) (φ : ℝ) : rot n φ ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rot_conjTranspose hn,
    ← rot_add hn, add_neg_cancel, rot_zero hn]

lemma continuous_rot (hn : 0 < n) : Continuous (rot n) := by
  have : rot n = fun φ : ℝ => Matrix.diagonal fun x : Qubits n =>
      Complex.exp ((if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * φ * Complex.I) := funext (rot_eq hn)
  rw [this]
  refine Continuous.matrix_diagonal (continuous_pi fun x => ?_)
  fun_prop

lemma xiLaw_eq : xiLaw n = Measure.map (rot n)
    (ProbabilityTheory.cond volume (Set.Ico 0 (2 * Real.pi))) := rfl

lemma xi_prob : IsProbabilityMeasure
    (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ico 0 (2 * Real.pi))) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

lemma good_xi (hn : 0 < n) : Good (xiLaw n) := by
  have := xi_prob
  rw [xiLaw_eq]
  refine ⟨Measure.isProbabilityMeasure_map (continuous_rot hn).measurable.aemeasurable, ?_⟩
  have hcl : IsClosed {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} := by
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  rw [ae_map_iff (continuous_rot hn).measurable.aemeasurable hcl.measurableSet]
  exact Filter.Eventually.of_forall (rot_mem hn)

lemma xi_moment_apply (hn : 0 < n) (x y : Idx n t) :
    balancedUnitaryMoment (xiLaw n) t x y
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0:ℝ)..(2 * Real.pi), momentRep t (rot n φ) x y := by
  rw [moment_apply, xiLaw_eq, integral_map (continuous_rot hn).measurable.aemeasurable
    (continuous_momentRep_apply x y).aestronglyMeasurable, ProbabilityTheory.cond,
    integral_smul_measure, Real.volume_Ico, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ico_eq_integral_Ioc]

lemma momentRep_rot_mul_xi (hn : 0 < n) (ψ : ℝ) :
    momentRep t (rot n ψ) * balancedUnitaryMoment (xiLaw n) t
      = balancedUnitaryMoment (xiLaw n) t := by
  ext x y
  have hc : ∀ a b : Idx n t, Continuous fun φ => momentRep t (rot n φ) a b := fun a b =>
    (continuous_momentRep_apply a b).comp (continuous_rot hn)
  have hper : Function.Periodic (fun φ => momentRep t (rot n φ) x y) (2 * Real.pi) := by
    intro φ
    simp only [rot_periodic hn φ]
  rw [Matrix.mul_apply]
  simp only [xi_moment_apply hn, mul_smul_comm]
  rw [← Finset.smul_sum]
  congr 1
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum
    (fun z _ => (continuous_const.fun_mul (hc z y)).intervalIntegrable _ _)]
  have e : (fun φ => ∑ z, momentRep t (rot n ψ) x z * momentRep t (rot n φ) z y)
      = fun φ => momentRep t (rot n (ψ + φ)) x y := by
    funext φ
    rw [rot_add hn, momentRep_mul, Matrix.mul_apply]
  rw [e, intervalIntegral.integral_comp_add_left (fun φ => momentRep t (rot n φ) x y), add_zero]
  have := hper.intervalIntegral_add_eq ψ 0
  rwa [zero_add] at this

lemma xi_proj (hn : 0 < n) : (balancedUnitaryMoment (xiLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (xiLaw n) t * balancedUnitaryMoment (xiLaw n) t
      = balancedUnitaryMoment (xiLaw n) t := by
  have hcl : IsClosed (Set.range (rot n)) := by
    have e : Set.range (rot n) = rot n '' Set.Icc 0 (0 + 2 * Real.pi) :=
      ((rot_periodic hn).image_Icc Real.two_pi_pos 0).symm
    rw [e]
    exact (isCompact_Icc.image (continuous_rot hn)).isClosed
  have hae : ∀ᵐ U ∂xiLaw n, U ∈ Set.range (rot n) := by
    rw [xiLaw_eq]
    exact (ae_map_iff (continuous_rot hn).measurable.aemeasurable hcl.measurableSet).mpr
      (Filter.Eventually.of_forall fun φ => ⟨φ, rfl⟩)
  refine proj_of_invariant (good_xi hn) ?_ ?_
  · filter_upwards [hae] with U hU
    obtain ⟨φ, rfl⟩ := hU
    exact momentRep_rot_mul_xi hn φ
  · filter_upwards [hae] with U hU
    obtain ⟨φ, rfl⟩ := hU
    rw [rot_conjTranspose hn]
    exact momentRep_rot_mul_xi hn _

/-! ### The local Clifford law -/

lemma edgeLift_conjTranspose (i : Fin n) (U : QMat 2) :
    (edgeLift i U)ᴴ = edgeLift i Uᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  simp only [edgeLift]
  have h : (∀ q, q ≠ i → q ≠ nextWire i → y q = x q)
      ↔ (∀ q, q ≠ i → q ≠ nextWire i → x q = y q) :=
    ⟨fun h q h1 h2 => (h q h1 h2).symm, fun h q h1 h2 => (h q h1 h2).symm⟩
  by_cases hc : ∀ q, q ≠ i → q ≠ nextWire i → x q = y q
  · rw [if_pos (h.mpr hc), if_pos hc, Matrix.conjTranspose_apply]
  · rw [if_neg (mt h.mp hc), if_neg hc, star_zero]

lemma edgeLift_smul (i : Fin n) (c : ℂ) (U : QMat 2) :
    edgeLift i (c • U) = c • edgeLift i U := by
  ext x y
  simp only [edgeLift, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The matrix of the update `g` on edge `i`. -/
def eg (i : Fin n) (g : Clifford.ProjectiveGroup 2) : QMat n :=
  edgeLift i (Clifford.representative g).val.val

lemma eg_mem (hn : 2 ≤ n) (i : Fin n) (g : Clifford.ProjectiveGroup 2) :
    ∃ V : Clifford.normalizer n, (V.val : QMat n) = eg i g := by
  obtain ⟨V, hV, e⟩ := (QuantumHMMR.eq_20 n).2.2.2.1 hn i (Clifford.representative g)
  exact ⟨⟨V, hV⟩, e⟩

lemma chiLaw_eq (G : Finset (Clifford.ProjectiveGroup 2)) : chiLaw G n
    = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, ((G.card : ℝ≥0∞)⁻¹ • ∑ g ∈ G, Measure.dirac (eg i g)) := rfl

lemma good_chi (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty) :
    Good (chiLaw (n := n) G) := by
  rw [chiLaw_eq]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  constructor
  · constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.inv_mul_cancel hG0 (ENNReal.natCast_ne_top _), mul_one,
      ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _)]
  · rw [ae_iff, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
    intro g _
    obtain ⟨V, hV⟩ := eg_mem hn i g
    rw [Measure.dirac_apply]
    simp [← hV, V.val.2]

lemma chi_moment (G : Finset (Clifford.ProjectiveGroup 2)) (hG : G.Nonempty) (hn : 0 < n) :
    balancedUnitaryMoment (chiLaw (n := n) G) t
      = (n : ℂ)⁻¹ • ∑ i : Fin n, (G.card : ℂ)⁻¹ • ∑ g ∈ G, momentRep t (eg i g) := by
  ext x y
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have h1 : ∀ i : Fin n, ∀ g, Integrable (fun U => momentRep t U x y) (Measure.dirac (eg i g)) :=
    fun i g => integrable_dirac (by simp)
  have h2 : ∀ i : Fin n, Integrable (fun U => momentRep t U x y)
      ((G.card : ℝ≥0∞)⁻¹ • ∑ g ∈ G, Measure.dirac (eg i g)) := fun i =>
    (integrable_finsetSum_measure.mpr fun g _ => h1 i g).smul_measure (ENNReal.inv_ne_top.mpr hG0)
  rw [moment_apply, chiLaw_eq, integral_smul_measure, integral_finsetSum_measure fun i _ => h2 i]
  simp only [integral_smul_measure, integral_finsetSum_measure fun g _ => h1 _ g, integral_dirac,
    Matrix.smul_apply, Matrix.sum_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

lemma chi_herm (hn : 0 < n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : IsCliffordGenSet G) :
    (balancedUnitaryMoment (chiLaw (n := n) G) t).IsHermitian := by
  have hne : G.Nonempty := ⟨_, hG.1⟩
  unfold Matrix.IsHermitian
  rw [chi_moment G hne hn]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  set σ : Clifford.ProjectiveGroup 2 → Clifford.ProjectiveGroup 2 :=
    fun g => Quotient.mk (Clifford.phaseSetoid 2) (Clifford.representative g)⁻¹ with hσ
  have hσm : ∀ g ∈ G, σ g ∈ G := hG.2.1
  have hrep : ∀ g, ∃ c : ℂ, c * conj c = 1 ∧ ((Clifford.representative (σ g)).val.val : QMat 2)
      = c • ((Clifford.representative g).val.val : QMat 2)ᴴ := by
    intro g
    obtain ⟨c, hc, e⟩ := phase_of_mk_eq (mk_representative (σ g))
    exact ⟨c, hc, e⟩
  have hinv : ∀ g, σ (σ g) = g := by
    intro g
    obtain ⟨c, hc, e⟩ := hrep g
    conv_rhs => rw [← mk_representative g]
    apply Quotient.sound
    show conjSuperop _ = conjSuperop _
    have e' : (((Clifford.representative (σ g))⁻¹).val.val : QMat 2)
        = conj c • ((Clifford.representative g).val.val : QMat 2) := by
      show ((Clifford.representative (σ g)).val.val : QMat 2)ᴴ = _
      rw [e, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, RCLike.star_def]
    funext ρ
    simp only [conjSuperop, e', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, RCLike.star_def, Complex.conj_conj]
    rw [hc, one_smul]
  have hR : ∀ g, momentRep t (eg i (σ g)) = (momentRep t (eg i g))ᴴ := by
    intro g
    obtain ⟨c, hc, e⟩ := hrep g
    rw [eg, e, edgeLift_smul, momentRep_smul c hc, ← edgeLift_conjTranspose,
      momentRep_conjTranspose, eg]
  refine Finset.sum_nbij' σ σ hσm hσm (fun g _ => hinv g) (fun g _ => hinv g) fun g _ => ?_
  rw [hR]

section Chi

variable [Fintype (Clifford.ProjectiveGroup n)]

lemma chi_mul_clifford (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)}
    (hG : G.Nonempty) :
    balancedUnitaryMoment (chiLaw (n := n) G) t * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  refine moment_mul_of_ae (good_chi hn hG) _ ?_
  have hae : ∀ᵐ U ∂chiLaw (n := n) G, ∃ W : Clifford.normalizer n, (W.val : QMat n) = U := by
    rw [chiLaw_eq, ae_iff, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
    intro g _
    obtain ⟨V, hV⟩ := eg_mem hn i g
    have h : eg i g ∉ {a : QMat n | ¬∃ W : Clifford.normalizer n, (W.val : QMat n) = a} :=
      fun h => h ⟨V, hV⟩
    have hfin : {a : QMat n | ¬∃ W : Clifford.normalizer n, (W.val : QMat n) = a}
        = (Set.range fun W : Clifford.normalizer n => (W.val : QMat n))ᶜ := rfl
    rw [Measure.dirac_apply, Set.indicator_of_notMem h]
  filter_upwards [hae] with U hU
  obtain ⟨W, rfl⟩ := hU
  exact momentRep_mul_clifford W

end Chi

/-! ### Mixtures and the one-step law -/

/-! ### Quadratic forms -/

section QF

variable {ι : Type*} [Fintype ι]

section Norm

variable [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

end Norm

end QF

/-! ### The packaged facts used by Eqs. (16), (17) and the eigenvalue count -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Mχ MC MH Mξ : Matrix ι ι ℂ} {γ a n : ℝ}

end

end QuantumHMMR.Dev.Mom
end
end

section
/-! Pauli and Clifford facts used for Lemma 4.2. -/

noncomputable section

open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Papers.Independent.Extend50.P45 Matrix
open scoped ComplexConjugate

namespace QuantumHMMR.Dev.L42

open QuantumHMMR.Dev.Eq20

variable {n : ℕ}

/-! ### Pauli words with fourth-root phases -/

def IsPG (M : QMat n) : Prop := ∃ r : ℂ, ∃ x : Lab n, r ^ 4 = 1 ∧ M = r • W x

lemma k1_pow (a b : ZMod 2) : k1 a b ^ 4 = 1 := by
  unfold k1; split_ifs
  · exact Complex.I_pow_four
  · exact one_pow _

lemma kap_pow (x : Lab n) : kap x ^ 4 = 1 := by
  unfold kap
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun q _ => k1_pow _ _

lemma sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma prodsgn_sq (f : Fin n → ZMod 2) : (∏ q, sgn (f q)) * (∏ q, sgn (f q)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q _ => sgn_sq _

lemma prodsgn_pow (f : Fin n → ZMod 2) : (∏ q, sgn (f q)) ^ 4 = 1 := by
  have h := prodsgn_sq f
  linear_combination ((∏ q, sgn (f q)) * (∏ q, sgn (f q)) + 1) * h

lemma cc_pow (x y : Lab n) : cc x y ^ 4 = 1 := by
  unfold cc
  rw [div_pow, mul_pow, mul_pow, kap_pow, kap_pow, kap_pow, prodsgn_pow]
  norm_num

lemma root_conj {r : ℂ} (h : r ^ 4 = 1) : r * conj r = 1 := by
  have h1 : ‖r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h (by norm_num)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  norm_num

lemma root_ipow {r : ℂ} (h : r ^ 4 = 1) : ∃ k : Fin 4, r = Complex.I ^ (k : ℕ) := by
  have h' : (r - 1) * (r + 1) * (r - Complex.I) * (r + Complex.I) = 0 := by
    have : (r - 1) * (r + 1) * (r - Complex.I) * (r + Complex.I)
        = (r ^ 2 - 1) * (r ^ 2 - Complex.I ^ 2) := by ring
    rw [this, Complex.I_sq]
    linear_combination h
  rcases mul_eq_zero.1 h' with h' | h4
  · rcases mul_eq_zero.1 h' with h' | h3
    · rcases mul_eq_zero.1 h' with h1 | h2
      · exact ⟨0, by simpa using sub_eq_zero.1 h1⟩
      · refine ⟨2, ?_⟩
        rw [eq_neg_of_add_eq_zero_left h2]
        simp [Complex.I_sq]
    · exact ⟨1, by simpa using sub_eq_zero.1 h3⟩
  · refine ⟨3, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h4]
    show -Complex.I = Complex.I ^ 3
    rw [pow_succ, Complex.I_sq]; ring

lemma ipow_pow (k : ℕ) : (Complex.I ^ k) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

lemma W_star (x : Lab n) : (W x)ᴴ = W x := pauliOps_star _

lemma IsPG_W (x : Lab n) : IsPG (W x) := ⟨1, x, one_pow _, (one_smul _ _).symm⟩

lemma IsPG.smul {M : QMat n} (h : IsPG M) {s : ℂ} (hs : s ^ 4 = 1) : IsPG (s • M) := by
  obtain ⟨r, x, hr, rfl⟩ := h
  exact ⟨s * r, x, by rw [mul_pow, hs, hr, one_mul], smul_smul _ _ _⟩

lemma IsPG.mul {M N : QMat n} (h : IsPG M) (h' : IsPG N) : IsPG (M * N) := by
  obtain ⟨r, x, hr, rfl⟩ := h
  obtain ⟨s, y, hs, rfl⟩ := h'
  refine ⟨r * s * cc x y, x + y, by rw [mul_pow, mul_pow, hr, hs, cc_pow]; norm_num, ?_⟩
  rw [smul_mul_smul_comm, W_mul, smul_smul]

lemma IsPG_one : IsPG (1 : QMat n) := ⟨1, 0, one_pow _, by rw [one_smul, W_zero]⟩

lemma IsPG.star {M : QMat n} (h : IsPG M) : IsPG Mᴴ := by
  obtain ⟨r, x, hr, rfl⟩ := h
  refine ⟨conj r, x, by rw [← map_pow, hr, map_one], ?_⟩
  rw [conjTranspose_smul, W_star, RCLike.star_def]

lemma IsPG.mem_unitary {M : QMat n} (h : IsPG M) : M ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨r, x, hr, rfl⟩ := h
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, W_star, smul_mul_smul_comm,
    W_sq, RCLike.star_def, root_conj hr, one_smul]

lemma mem_pauliGroup_iff (V : unitaryGroup (Qubits n) ℂ) : V ∈ pauliGroup n ↔ IsPG (V : QMat n) := by
  constructor
  · intro hV
    unfold pauliGroup at hV
    induction hV using Subgroup.closure_induction with
    | mem U hU =>
      obtain ⟨P, hP⟩ := hU
      obtain ⟨x, hx⟩ := letters_surj P.ops
      exact ⟨_, x, ipow_pow _, by rw [hP, toMatrix_eq, hx]⟩
    | one => exact IsPG_one
    | mul a b _ _ ha hb => exact ha.mul hb
    | inv a _ ha =>
      have : ((a⁻¹ : unitaryGroup (Qubits n) ℂ) : QMat n) = (a : QMat n)ᴴ := rfl
      rw [this]
      exact ha.star
  · rintro ⟨r, x, hr, hV⟩
    obtain ⟨k, hk⟩ := root_ipow hr
    refine Subgroup.subset_closure ⟨⟨(k.val : ZMod 4), fun i => letter (x.1 i) (x.2 i)⟩, ?_⟩
    rw [hV, toMatrix_eq, hk]
    have : ((k.val : ZMod 4)).val = k.val := ZMod.val_cast_of_lt k.isLt
    dsimp only
    rw [this]
    rfl

/-- Conjugation by `C` preserves Pauli words. -/
def Pres (C : QMat n) : Prop := ∀ M : QMat n, IsPG M → IsPG (C * M * Cᴴ)

lemma mem_normalizer_iff' (C : unitaryGroup (Qubits n) ℂ) :
    C ∈ Clifford.normalizer n ↔ Pres (C : QMat n) ∧ Pres (C : QMat n)ᴴ := by
  constructor
  · intro hC
    have key : ∀ D : unitaryGroup (Qubits n) ℂ, D ∈ Clifford.normalizer n → Pres (D : QMat n) := by
      intro D hD M hM
      have h1 : (⟨M, hM.mem_unitary⟩ : unitaryGroup (Qubits n) ℂ) ∈ pauliGroup n :=
        (mem_pauliGroup_iff _).2 hM
      have h2 := (Subgroup.mem_normalizer_iff.1 hD _).1 h1
      exact (mem_pauliGroup_iff _).1 h2
    exact ⟨key C hC, key C⁻¹ (inv_mem hC)⟩
  · rintro ⟨h1, h2⟩
    refine Subgroup.mem_normalizer_iff.2 fun U => ⟨fun hU => ?_, fun hU => ?_⟩
    · exact (mem_pauliGroup_iff _).2 (h1 _ ((mem_pauliGroup_iff _).1 hU))
    · have h3 := h2 _ ((mem_pauliGroup_iff _).1 hU)
      have hC : (C : QMat n)ᴴ * (C : QMat n) = 1 := mem_unitaryGroup_iff'.1 C.2
      have e : (C : QMat n)ᴴ * ((C * U * C⁻¹ : unitaryGroup (Qubits n) ℂ) : QMat n) * (C : QMat n)ᴴᴴ
          = (U : QMat n) := by
        change (C : QMat n)ᴴ * ((C : QMat n) * (U : QMat n) * (C : QMat n)ᴴ) * (C : QMat n)ᴴᴴ = _
        rw [conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [hC, Matrix.mul_one, ← Matrix.mul_assoc, hC, Matrix.one_mul]
      rw [e] at h3
      exact (mem_pauliGroup_iff _).2 h3

/-! ### Transitivity of the Clifford group on Pauli words -/

def Anti (x y : Lab n) : Prop := W x * W y = -(W y * W x)

lemma comm_or_anti (x y : Lab n) : W x * W y = W y * W x ∨ Anti x y := by
  have key : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ W x * W y = s • (W y * W x) := by
    set a := ∏ q, sgn (x.2 q * y.1 q) with ha
    set b := ∏ q, sgn (y.2 q * x.1 q) with hb
    have hb2 : b * b = 1 := prodsgn_sq _
    have ha2 : a * a = 1 := prodsgn_sq _
    refine ⟨a * b, mul_self_eq_one_iff.1 (by linear_combination (a * a) * hb2 + ha2), ?_⟩
    rw [W_mul, W_mul, smul_smul, add_comm y x]
    congr 1
    unfold cc
    rw [add_comm y x, ← ha, ← hb]
    linear_combination (-(kap x * kap y * a / kap (x + y))) * hb2
  obtain ⟨s, rfl | rfl, h⟩ := key
  · exact Or.inl (by rw [h, one_smul])
  · exact Or.inr (by rw [Anti, h, neg_one_smul])

lemma anti_of_single (x y : Lab n) (j : Fin n)
    (h0 : ∀ q, q ≠ j → x.2 q * y.1 q + y.2 q * x.1 q = 0)
    (h1 : x.2 j * y.1 j + y.2 j * x.1 j = 1) : Anti x y := by
  set a := ∏ q, sgn (x.2 q * y.1 q) with ha
  set b := ∏ q, sgn (y.2 q * x.1 q) with hb
  have hab : a * b = -1 := by
    rw [ha, hb, ← Finset.prod_mul_distrib, Finset.prod_eq_single j]
    · rw [← sgn_add, h1]
      simp [sgn]
    · intro q _ hq
      rw [← sgn_add, h0 q hq]
      simp [sgn]
    · simp
  have hb2 : b * b = 1 := prodsgn_sq _
  unfold Anti
  rw [W_mul, W_mul, add_comm y x, ← neg_smul]
  congr 1
  unfold cc
  rw [add_comm y x, ← ha, ← hb]
  have : a = -b := by linear_combination b * hab - a * hb2
  rw [this]
  ring

lemma swap_clifford (a b : Lab n) (h : Anti a b) :
    ∃ V ∈ Clifford.normalizer n, (V : QMat n) * W b * (V : QMat n)ᴴ = W a := by
  set P := W a with hP
  set Q := W b with hQ
  have hPQ : P * Q = -(Q * P) := h
  have hPP : P * P = 1 := W_sq _
  have hQQ : Q * Q = 1 := W_sq _
  set c : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹ with hc
  have hc2 : c * c = 2⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set V : QMat n := c • (P + Q) with hV
  have hVs : Vᴴ = V := by
    rw [hV, conjTranspose_smul, conjTranspose_add, hP, hQ, W_star, W_star, hc, RCLike.star_def,
      Complex.conj_ofReal]
  clear_value V
  have half : ∀ X : QMat n, (2⁻¹ : ℂ) • (X + X) = X := fun X => by
    rw [← two_smul ℂ X, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hconj : ∀ R : QMat n, V * R * V = (2⁻¹ : ℂ) • ((P + Q) * R * (P + Q)) := by
    intro R
    rw [hV, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc2]
  have hsq : V * V = 1 := by
    have h2 : (P + Q) * (P + Q) = 1 + 1 := by
      rw [add_mul, mul_add, mul_add, hPP, hQQ, hPQ]; abel
    rw [hV, smul_mul_smul_comm, hc2, h2, half]
  have hVu : V ∈ unitaryGroup (Qubits n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hVs, hsq]
  have hQ' : V * Q * V = P := by
    have h2 : (P + Q) * Q * (P + Q) = P + P := by
      have e1 : P * Q * P = -Q := by
        rw [hPQ, neg_mul, mul_assoc, hPP, mul_one]
      have e2 : P * Q * Q = P := by rw [mul_assoc, hQQ, mul_one]
      rw [add_mul, add_mul, mul_add, mul_add, e1, e2, hQQ, one_mul, one_mul]
      abel
    rw [hconj, h2, half]
  have hpres : Pres V := by
    intro M hM
    obtain ⟨r, z, hr, rfl⟩ := hM
    have er : V * (r • W z) * Vᴴ = r • (V * W z * V) := by
      rw [hVs, Matrix.mul_smul, Matrix.smul_mul]
    rw [er]
    refine IsPG.smul ?_ hr
    set R := W z with hR
    have hRR : IsPG R := IsPG_W z
    have neg1 : ∀ X : QMat n, IsPG X → IsPG (-X) := fun X hX => by
      rw [← neg_one_smul ℂ]; exact hX.smul (by norm_num)
    rcases comm_or_anti a z with h1 | h1 <;> rcases comm_or_anti b z with h2 | h2
    · rw [← hP, ← hR] at h1
      rw [← hQ, ← hR] at h2
      have e : V * R = R * V := by
        rw [hV, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h1, h2]
      rw [e, mul_assoc, hsq, mul_one]; exact hRR
    · rw [← hP, ← hR] at h1
      unfold Anti at h2
      rw [← hQ, ← hR] at h2
      have e : (P + Q) * R = R * (P - Q) := by
        rw [add_mul, mul_sub, h1, h2, sub_eq_add_neg]
      have e2 : (P - Q) * (P + Q) = Q * (-P) + Q * (-P) := by
        rw [sub_mul, mul_add, mul_add, hPP, hQQ, hPQ, mul_neg]; abel
      have e3 : V * R * V = R * (Q * (-P)) := by
        rw [hconj, e, mul_assoc, e2, mul_add, half]
      rw [e3]
      exact hRR.mul ((IsPG_W b).mul (neg1 _ (IsPG_W a)))
    · unfold Anti at h1
      rw [← hP, ← hR] at h1
      rw [← hQ, ← hR] at h2
      have e : (P + Q) * R = R * (Q - P) := by
        rw [add_mul, mul_sub, h1, h2, sub_eq_add_neg, add_comm]
      have e2 : (Q - P) * (P + Q) = P * (-Q) + P * (-Q) := by
        have hQP : Q * P = -(P * Q) := by rw [hPQ, neg_neg]
        rw [sub_mul, mul_add, mul_add, hPP, hQQ, hQP, mul_neg]; abel
      have e3 : V * R * V = R * (P * (-Q)) := by
        rw [hconj, e, mul_assoc, e2, mul_add, half]
      rw [e3]
      exact hRR.mul ((IsPG_W a).mul (neg1 _ (IsPG_W b)))
    · unfold Anti at h1 h2
      rw [← hP, ← hR] at h1
      rw [← hQ, ← hR] at h2
      have e : V * R = -(R * V) := by
        rw [hV, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h1, h2, ← neg_add, smul_neg]
      rw [e, neg_mul, mul_assoc, hsq, mul_one]; exact neg1 _ hRR
  refine ⟨⟨V, hVu⟩, (mem_normalizer_iff' _).2 ⟨hpres, ?_⟩, ?_⟩
  · show Pres Vᴴ
    rw [hVs]; exact hpres
  · show V * Q * Vᴴ = P
    rw [hVs, hQ']

def Z0 (i0 : Fin n) : Lab n := (0, Pi.single i0 1)

lemma z2_ne {a : ZMod 2} (h : a ≠ 0) : a = 1 := (z2 a).resolve_left h

lemma trans_Z0 (i0 : Fin n) (x : Lab n) (hx : x ≠ 0) :
    ∃ V ∈ Clifford.normalizer n, (V : QMat n) * W (Z0 i0) * (V : QMat n)ᴴ = W x := by
  have anti_Z : ∀ y : Lab n, y.1 i0 = 1 → Anti y (Z0 i0) := by
    intro y hy
    refine anti_of_single _ _ i0 (fun q hq => ?_) ?_
    · simp [Z0, hq]
    · simp [Z0, hy]
  by_cases h1 : x.1 i0 = 0
  swap
  · exact swap_clifford x (Z0 i0) (anti_Z x (z2_ne h1))
  by_cases hxZ : x = Z0 i0
  · refine ⟨1, one_mem _, ?_⟩
    rw [hxZ]
    simp
  have : ∃ z : Lab n, Anti z (Z0 i0) ∧ Anti x z := by
    by_cases h2 : x.2 i0 = 0
    swap
    · refine ⟨(Pi.single i0 1, 0), anti_Z _ (by simp), anti_of_single _ _ i0 (fun q hq => ?_) ?_⟩
      · simp [hq]
      · simp [h1, z2_ne h2]
    have : ∃ j, j ≠ i0 ∧ (x.1 j ≠ 0 ∨ x.2 j ≠ 0) := by
      by_contra hc
      push Not at hc
      refine hx (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
      · by_cases hj : j = i0
        · rw [hj]; exact h1
        · exact (hc j hj).1
      · by_cases hj : j = i0
        · rw [hj]; exact h2
        · exact (hc j hj).2
    obtain ⟨j, hj, hxj⟩ := this
    by_cases h3 : x.1 j = 0
    · have h4 : x.2 j = 1 := z2_ne (hxj.resolve_left (not_not_intro h3))
      refine ⟨(Pi.single i0 1 + Pi.single j 1, 0), anti_Z _ (by simp [hj.symm]),
        anti_of_single _ _ j (fun q hq => ?_) ?_⟩
      · by_cases hq0 : q = i0
        · subst hq0; simp [h2]
        · simp [hq0, hq]
      · simp [hj, h4]
    · have h4 : x.1 j = 1 := z2_ne h3
      refine ⟨(Pi.single i0 1, Pi.single j 1), anti_Z _ (by simp),
        anti_of_single _ _ j (fun q hq => ?_) ?_⟩
      · by_cases hq0 : q = i0
        · subst hq0; simp [h2, h1, hq]
        · simp [hq0, hq]
      · simp [hj, h4]
  obtain ⟨z, hz1, hz2⟩ := this
  obtain ⟨V1, hV1, e1⟩ := swap_clifford z (Z0 i0) hz1
  obtain ⟨V2, hV2, e2⟩ := swap_clifford x z hz2
  refine ⟨V2 * V1, mul_mem hV2 hV1, ?_⟩
  change ((V2 : QMat n) * (V1 : QMat n)) * W (Z0 i0) * ((V2 : QMat n) * (V1 : QMat n))ᴴ = W x
  rw [conjTranspose_mul, ← e2, ← e1]
  simp only [Matrix.mul_assoc]

/-! ### Determinants -/

lemma W_Z0 (i0 : Fin n) : W (Z0 i0) = Matrix.diagonal fun y : Qubits n => if y i0 then -1 else 1 := by
  ext y z
  have hs : ∀ z : Qubits n, shift (Z0 i0).1 z = z := fun z => by
    funext q; simp [shift, Z0]
  have hk : kap (Z0 i0) = 1 := by
    unfold kap
    exact Finset.prod_eq_one fun q _ => by simp [k1, Z0]
  have hc : chi (Z0 i0).2 z = if z i0 then -1 else 1 := by
    unfold chi
    rw [Finset.prod_eq_single i0]
    · cases z i0 <;> simp [Z0, bz, sgn]
    · intro q _ hq; simp [Z0, hq, sgn]
    · simp
  rw [W_apply, hs, hk, hc, one_mul, diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h, if_neg h]

lemma det_W (hn : 2 ≤ n) (x : Lab n) : (W x).det = 1 := by
  by_cases hx : x = 0
  · rw [hx, W_zero, det_one]
  obtain ⟨V, _, e⟩ := trans_Z0 (⟨0, by omega⟩ : Fin n) x hx
  have hV : (V : QMat n) * (V : QMat n)ᴴ = 1 := mem_unitaryGroup_iff.1 V.2
  have h1 : (W x).det = (W (Z0 (⟨0, by omega⟩ : Fin n))).det := by
    rw [← e, det_mul, det_mul, mul_right_comm, ← det_mul (V : QMat n), hV, det_one, one_mul]
  rw [h1, W_Z0, det_diagonal]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← Equiv.prod_comp (Fin.consEquiv fun _ : Fin (m + 2) => Bool), Fintype.prod_prod_type]
  have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
  simp only [h0, Fin.consEquiv_apply, Fin.cons_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, Fintype.prod_bool]
  simp only [if_true, Bool.false_eq_true, if_false, one_pow, mul_one]
  exact Even.neg_one_pow (by rw [pow_succ]; exact even_two.mul_left _)

lemma det_PG (hn : 2 ≤ n) {M : QMat n} (hM : IsPG M) : M.det = 1 := by
  obtain ⟨r, x, hr, rfl⟩ := hM
  rw [det_smul, det_W hn, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 from rfl, pow_mul, hr, one_pow]

/-! ### Translation to the `ConstGapCircuits` index type -/

abbrev eQ (n : ℕ) : ConstGapCircuits.Qubits n ≃ Qubits n :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv

def qm (A : ConstGapCircuits.Mat n) : QMat n := A.submatrix (eQ n).symm (eQ n).symm

def cm (A : QMat n) : ConstGapCircuits.Mat n := A.submatrix (eQ n) (eQ n)

lemma qm_cm (A : QMat n) : qm (cm A) = A := by
  ext x y; simp only [qm, cm, submatrix_apply, Equiv.apply_symm_apply]

lemma cm_qm (A : ConstGapCircuits.Mat n) : cm (qm A) = A := by
  ext x y; simp only [qm, cm, submatrix_apply, Equiv.symm_apply_apply]

lemma qm_mul (A B : ConstGapCircuits.Mat n) : qm (A * B) = qm A * qm B := by
  unfold qm; rw [submatrix_mul_equiv]

lemma cm_mul (A B : QMat n) : cm (A * B) = cm A * cm B := by
  unfold cm; rw [submatrix_mul_equiv]

lemma qm_one : qm (1 : ConstGapCircuits.Mat n) = 1 := submatrix_one_equiv _

lemma cm_one : cm (1 : QMat n) = 1 := submatrix_one_equiv _

lemma qm_star (A : ConstGapCircuits.Mat n) : qm Aᴴ = (qm A)ᴴ := (conjTranspose_submatrix _ _ _).symm

lemma cm_star (A : QMat n) : cm Aᴴ = (cm A)ᴴ := (conjTranspose_submatrix _ _ _).symm

lemma qm_smul (c : ℂ) (A : ConstGapCircuits.Mat n) : qm (c • A) = c • qm A := rfl

lemma det_cm (A : QMat n) : (cm A).det = A.det := det_submatrix_equiv_self _ _

def lf (p : Fin 4) : Pauli :=
  if p = 0 then .I else if p = 1 then .X else if p = 2 then .Y else .Z

lemma pauliSingle_apply (p : Fin 4) (a b : Fin 2) :
    ConstGapCircuits.pauliSingle p a b = (lf p).mat (finTwoEquiv a) (finTwoEquiv b) := by
  have h0 : finTwoEquiv 0 = false := rfl
  have h1 : finTwoEquiv 1 = true := rfl
  fin_cases p <;> fin_cases a <;> fin_cases b <;>
    simp [ConstGapCircuits.pauliSingle, lf, Pauli.mat, pauliX, pauliY, pauliZ, h0, h1]

lemma qm_pauli (p : Fin n → Fin 4) : qm (ConstGapCircuits.pauli p) = pauliOps fun i => lf (p i) := by
  ext x y
  rw [pauliOps_apply]
  simp only [qm, submatrix_apply, ConstGapCircuits.pauli]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pauliSingle_apply]
  congr 1 <;> exact finTwoEquiv.apply_symm_apply _

lemma lf_surj : Function.Surjective lf := by
  intro P
  cases P
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

lemma mem_special_iff (U : ConstGapCircuits.SU n) :
    U ∈ ConstGapCircuits.specialPauliSet n ↔ IsPG (qm (U : ConstGapCircuits.Mat n)) := by
  constructor
  · rintro ⟨k, p, h⟩
    obtain ⟨x, hx⟩ := letters_surj fun i => lf (p i)
    refine ⟨_, x, ipow_pow k.val, ?_⟩
    rw [h, qm_smul, qm_pauli, hx]
  · rintro ⟨r, x, hr, h⟩
    obtain ⟨k, hk⟩ := root_ipow hr
    choose p hp using fun i : Fin n => lf_surj (letter (x.1 i) (x.2 i))
    refine ⟨k, p, ?_⟩
    have : qm (U : ConstGapCircuits.Mat n) = qm (Complex.I ^ (k : ℕ) • ConstGapCircuits.pauli p) := by
      rw [h, qm_smul, qm_pauli, ← hk]
      congr 1
      unfold W
      congr 1
      funext i
      exact (hp i).symm
    have := congrArg cm this
    rwa [cm_qm, cm_qm] at this

/-! ### Lifting to the special unitary group -/

lemma cm_mem_unitary {A : QMat n} (hA : A ∈ unitaryGroup (Qubits n) ℂ) :
    cm A ∈ unitaryGroup (ConstGapCircuits.Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← cm_star, ← cm_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hA, cm_one]

lemma qm_mem_unitary {A : ConstGapCircuits.Mat n}
    (hA : A ∈ unitaryGroup (ConstGapCircuits.Qubits n) ℂ) : qm A ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← qm_star, ← qm_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hA, qm_one]

lemma qm_su_mem (s : ConstGapCircuits.SU n) :
    qm (s : ConstGapCircuits.Mat n) ∈ unitaryGroup (Qubits n) ℂ :=
  qm_mem_unitary s.2.1

lemma su_lift {U : QMat n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ s : ConstGapCircuits.SU n, ∃ c : ℂ, c * conj c = 1 ∧ qm (s : ConstGapCircuits.Mat n) = c • U := by
  have hdet : (cm U).det * conj (cm U).det = 1 := by
    have := (det_of_mem_unitary (cm_mem_unitary hU)).2
    simpa [RCLike.star_def] using this
  have hd0 : (cm U).det ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  have hN : 0 < Fintype.card (ConstGapCircuits.Qubits n) := Fintype.card_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (cm U).det⁻¹ hN
  have hnd : ‖(cm U).det‖ = 1 := by
    have h2 : Complex.normSq (cm U).det = 1 := by
      have := hdet
      rw [Complex.mul_conj] at this
      exact_mod_cast this
    rw [Complex.norm_def, h2, Real.sqrt_one]
  have hnc : ‖c‖ = 1 := by
    have : ‖c‖ ^ Fintype.card (ConstGapCircuits.Qubits n) = 1 := by
      rw [← norm_pow, hc, norm_inv, hnd, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnc]; norm_num
  have hmem : c • cm U ∈ specialUnitaryGroup (ConstGapCircuits.Qubits n) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
        RCLike.star_def, hcc, one_smul, ← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.1 (cm_mem_unitary hU)
    · rw [det_smul, hc, inv_mul_cancel₀ hd0]
  refine ⟨⟨_, hmem⟩, c, hcc, ?_⟩
  show qm (c • cm U) = c • U
  rw [qm_smul, qm_cm]

lemma su_inv_coe (s : ConstGapCircuits.SU n) :
    ((s⁻¹ : ConstGapCircuits.SU n) : ConstGapCircuits.Mat n) = (s : ConstGapCircuits.Mat n)ᴴ := rfl

lemma cl_lift {C : unitaryGroup (Qubits n) ℂ} (hC : C ∈ Clifford.normalizer n) :
    ∃ h : ConstGapCircuits.Cl n, ∃ c : ℂ, c * conj c = 1 ∧
      qm (h.val : ConstGapCircuits.Mat n) = c • (C : QMat n) := by
  obtain ⟨s, c, hc, e⟩ := su_lift C.2
  obtain ⟨h1, h2⟩ := (mem_normalizer_iff' C).1 hC
  have conj1 : ∀ M : QMat n, (c • (C : QMat n)) * M * (c • (C : QMat n))ᴴ
      = (C : QMat n) * M * (C : QMat n)ᴴ := by
    intro M
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      RCLike.star_def, hc, one_smul]
  have conj2 : ∀ M : QMat n, (c • (C : QMat n))ᴴ * M * (c • (C : QMat n))
      = (C : QMat n)ᴴ * M * (C : QMat n) := by
    intro M
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      RCLike.star_def, mul_comm (conj c), hc, one_smul]
  have hmem : s ∈ ConstGapCircuits.clifford n := by
    change s ∈ Subgroup.normalizer (ConstGapCircuits.specialPauliSet n)
    rw [Subgroup.mem_set_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [mem_special_iff] at hx ⊢
      rw [Submonoid.coe_mul, Submonoid.coe_mul, su_inv_coe, qm_mul, qm_mul, qm_star, e, conj1]
      exact h1 _ hx
    · intro hx
      rw [mem_special_iff] at hx ⊢
      have ex : x = s⁻¹ * (s * x * s⁻¹) * s := by group
      rw [ex, Submonoid.coe_mul, Submonoid.coe_mul, su_inv_coe, qm_mul, qm_mul, qm_star, e, conj2]
      have h3 := h2 _ hx
      rwa [conjTranspose_conjTranspose] at h3
  exact ⟨⟨s, hmem⟩, c, hc, e⟩

/-! ### Local Cliffords are two-qubit Cliffords on a ring edge -/

section Local

variable {k : ℕ} (w : Fin k ↪ Fin n)

def ext0 (a : Qubits k) : Qubits n := Function.extend w a (fun _ => false)

lemma ext0_comp (a : Qubits k) : ext0 w a ∘ w = a := by
  funext i
  show Function.extend w a (fun _ => false) (w i) = a i
  exact w.injective.extend_apply _ _ i

lemma ext0_off (a : Qubits k) (q : Fin n) (hq : q ∉ Set.range w) : ext0 w a q = false :=
  Function.extend_apply' _ _ _ hq

lemma embed_restrict (A : QMat k) (a b : Qubits k) : embedOp A w (ext0 w a) (ext0 w b) = A a b := by
  simp only [embedOp, Matrix.of_apply, ext0_comp]
  rw [if_pos]
  intro q hq
  rw [ext0_off w a q hq, ext0_off w b q hq]

lemma embed_inj {A B : QMat k} (h : embedOp A w = embedOp B w) : A = B := by
  ext a b
  rw [← embed_restrict w A, h, embed_restrict]

def extz (a : Fin k → ZMod 2) : Fin n → ZMod 2 := Function.extend w a 0

lemma extz_w (a : Fin k → ZMod 2) (i : Fin k) : extz w a (w i) = a i := w.injective.extend_apply _ _ i

lemma extz_off (a : Fin k → ZMod 2) (q : Fin n) (hq : q ∉ Set.range w) : extz w a q = 0 :=
  Function.extend_apply' _ _ _ hq

lemma prod_off (f : Fin n → ℂ) (g : Fin k → ℂ) (h1 : ∀ i, f (w i) = g i)
    (h0 : ∀ q, q ∉ Set.range w → f q = 1) : ∏ q, f q = ∏ i, g i := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map w))]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => h1 i
  · intro q _ hq
    exact h0 q fun ⟨i, hi⟩ => hq (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)

lemma shift_cond (x : Fin n → ZMod 2) (hx : ∀ q, q ∉ Set.range w → x q = 0) (y z : Qubits n) :
    y = shift x z ↔ (∀ q, q ∉ Set.range w → y q = z q) ∧ y ∘ w = shift (x ∘ w) (z ∘ w) := by
  constructor
  · rintro rfl
    refine ⟨fun q hq => by simp [shift, hx q hq], rfl⟩
  · rintro ⟨h1, h2⟩
    funext q
    by_cases hq : q ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hq
      exact congrFun h2 i
    · rw [h1 q hq]; simp [shift, hx q hq]

lemma embed_PG {M : QMat k} (hM : IsPG M) : IsPG (embedOp M w) := by
  obtain ⟨r, x, hr, rfl⟩ := hM
  rw [embedOp_smul]
  refine IsPG.smul ?_ hr
  suffices embedOp (W x) w = W (extz w x.1, extz w x.2) by rw [this]; exact IsPG_W _
  have hk : kap (extz w x.1, extz w x.2) = kap x := by
    unfold kap
    refine prod_off w _ _ (fun i => by simp only [extz_w]) fun q hq => ?_
    simp only [extz_off w _ q hq]
    simp [k1]
  ext y z
  have hc : chi (extz w x.2) z = chi x.2 (z ∘ w) := by
    unfold chi
    refine prod_off w _ _ (fun i => by simp only [extz_w, Function.comp_apply]) fun q hq => ?_
    simp [extz_off w _ q hq, sgn]
  have e1 : extz w x.1 ∘ w = x.1 := funext fun i => extz_w w _ i
  have hs := shift_cond w (extz w x.1) (fun q hq => extz_off w _ q hq) y z
  rw [e1] at hs
  simp only [embedOp, Matrix.of_apply]
  rw [W_apply (extz w x.1, extz w x.2) y z]
  dsimp only
  rw [hk, hc, W_apply x]
  by_cases h : ∀ q, q ∉ Set.range w → y q = z q
  · rw [if_pos h]
    exact if_congr (by rw [hs, and_iff_right h]) rfl rfl
  · rw [if_neg h, if_neg (fun e => h (hs.1 e).1)]

lemma PG_of_embed {N : QMat k} (hN : N ≠ 0) (h : IsPG (embedOp N w)) : IsPG N := by
  obtain ⟨r, x, hr, e⟩ := h
  have hr0 : r ≠ 0 := fun h0 => by rw [h0] at hr; norm_num at hr
  have hent : ∀ a b : Qubits k, N a b = r * W x (ext0 w a) (ext0 w b) := by
    intro a b
    rw [← embed_restrict w N, e]
    rfl
  have hoff : ∀ q, q ∉ Set.range w → x.1 q = 0 := by
    intro q hq
    by_contra hne
    apply hN
    ext a b
    rw [hent, W_apply, if_neg, mul_zero]
    · rfl
    intro h
    have := congrFun h q
    simp only [shift, if_neg hne, ext0_off w _ q hq] at this
    exact Bool.false_ne_true this
  set y : Lab k := (x.1 ∘ w, x.2 ∘ w) with hy
  have hchi : ∀ b : Qubits k, chi x.2 (ext0 w b) = chi y.2 b := by
    intro b
    unfold chi
    refine prod_off w _ _ (fun i => ?_) fun q hq => ?_
    · have : ext0 w b (w i) = b i := congrFun (ext0_comp w b) i
      rw [this]; rfl
    · simp [ext0_off w _ q hq, bz, sgn]
  have hN' : N = (r * kap x / kap y) • W y := by
    ext a b
    rw [hent, Matrix.smul_apply, W_apply, W_apply, smul_eq_mul, hchi]
    have hc : ext0 w a = shift x.1 (ext0 w b) ↔ a = shift y.1 b := by
      rw [shift_cond w x.1 hoff, ext0_comp, ext0_comp]
      refine and_iff_right fun q hq => ?_
      rw [ext0_off w _ q hq, ext0_off w _ q hq]
    by_cases h : a = shift y.1 b
    · rw [if_pos h, if_pos (hc.2 h)]
      field_simp [kap_ne y]
    · rw [if_neg h, if_neg (mt hc.1 h), mul_zero, mul_zero]
  refine ⟨_, y, ?_, hN'⟩
  rw [div_pow, mul_pow, hr, kap_pow, kap_pow]
  norm_num

/-- A matrix commuting with everything supported off the range of `w` is an `embedOp`. -/
lemma eq_embed_of_comm (H : QMat n)
    (hH : ∀ A : QMat n,
      (∀ x y, (¬ ∀ q, q ∈ Set.range w → x q = y q) → A x y = 0) →
      (∀ x y x' y', (∀ q, q ∉ Set.range w → x q = x' q ∧ y q = y' q) →
        (∀ q, q ∈ Set.range w → x q = y q) → (∀ q, q ∈ Set.range w → x' q = y' q) →
        A x y = A x' y') → H * A = A * H) :
    H = embedOp (Matrix.of fun a b => H (ext0 w a) (ext0 w b)) w := by
  classical
  let mg : Qubits n → Qubits n → Qubits n := fun c s q => if q ∈ Set.range w then s q else c q
  have key : ∀ (a b : Qubits n) (x y : Qubits n),
      (if (∀ q, q ∉ Set.range w → y q = b q) then H x (mg a y) else 0) =
      (if (∀ q, q ∉ Set.range w → x q = a q) then H (mg b x) y else 0) := by
    intro a b x y
    set A : QMat n := Matrix.of fun u v =>
      if (∀ q, q ∈ Set.range w → u q = v q) ∧ (∀ q, q ∉ Set.range w → u q = a q ∧ v q = b q)
      then 1 else 0 with hA
    have hcomm := hH A (by
      intro u v h
      simp only [hA, Matrix.of_apply]
      rw [if_neg (fun e => h e.1)]) (by
      intro u v u' v' h h1 h2
      simp only [hA, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨_, h3⟩
        exact ⟨h2, fun q hq => ⟨(h q hq).1 ▸ (h3 q hq).1, (h q hq).2 ▸ (h3 q hq).2⟩⟩
      · rintro ⟨_, h3⟩
        exact ⟨h1, fun q hq => ⟨(h q hq).1.symm ▸ (h3 q hq).1, (h q hq).2.symm ▸ (h3 q hq).2⟩⟩)
    have e := congrFun (congrFun hcomm x) y
    have eL : (H * A) x y = if (∀ q, q ∉ Set.range w → y q = b q) then H x (mg a y) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (mg a y)]
      · simp only [hA, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h q hq; exact (h.2 q hq).2
        · intro h
          refine ⟨fun q hq => by simp only [mg, if_pos hq], fun q hq => ⟨by simp only [mg, if_neg hq], h q hq⟩⟩
      · intro v _ hv
        simp only [hA, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        refine hv (funext fun q => ?_)
        by_cases hq : q ∈ Set.range w
        · simp only [mg, if_pos hq]; exact h1 q hq
        · simp only [mg, if_neg hq]; exact (h2 q hq).1
      · simp
    have eR : (A * H) x y = if (∀ q, q ∉ Set.range w → x q = a q) then H (mg b x) y else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (mg b x)]
      · simp only [hA, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h q hq; exact (h.2 q hq).1
        · intro h
          refine ⟨fun q hq => by simp only [mg, if_pos hq], fun q hq => ⟨h q hq, by simp only [mg, if_neg hq]⟩⟩
      · intro u _ hu
        simp only [hA, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        refine hu (funext fun q => ?_)
        by_cases hq : q ∈ Set.range w
        · simp only [mg, if_pos hq]; exact (h1 q hq).symm
        · simp only [mg, if_neg hq]; exact (h2 q hq).2
      · simp
    rw [eL, eR] at e
    exact e
  have hext : ∀ x : Qubits n, mg (fun _ => false) x = ext0 w (x ∘ w) := by
    intro x
    funext q
    by_cases hq : q ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hq
      have : ext0 w (x ∘ w) (w i) = x (w i) := congrFun (ext0_comp w _) i
      rw [this]; simp [mg]
    · rw [ext0_off w _ q hq]; simp only [mg, if_neg hq]
  ext x y
  simp only [embedOp, Matrix.of_apply]
  by_cases h : ∀ q, q ∉ Set.range w → x q = y q
  · rw [if_pos h]
    -- move the outside configuration to zero
    have := key x (fun _ => false) x (ext0 w (y ∘ w))
    rw [if_pos (fun q hq => ext0_off w _ q hq), if_pos (fun q _ => rfl)] at this
    have e1 : mg x (ext0 w (y ∘ w)) = y := by
      funext q
      by_cases hq : q ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hq
        have : ext0 w (y ∘ w) (w i) = y (w i) := congrFun (ext0_comp w _) i
        simp only [mg]; rw [if_pos ⟨i, rfl⟩, this]
      · simp only [mg, if_neg hq]; exact h q hq
    rw [e1, hext] at this
    exact this
  · rw [if_neg h]
    have := key x y x y
    rw [if_pos (fun q _ => rfl)] at this
    have e1 : mg x y = y ∨ True := Or.inr trivial
    have h2 : (∀ q, q ∉ Set.range w → x q = x q) := fun _ _ => rfl
    rw [if_pos h2] at this
    have := key x x x y
    rw [if_neg (fun e => h fun q hq => (e q hq).symm), if_pos h2] at this
    have e2 : mg x x = x := by funext q; simp [mg]
    rw [e2] at this
    exact this.symm

end Local

lemma cl_local (hn : 2 ≤ n) (j : Fin (n - 1)) (h : ConstGapCircuits.Cl n)
    (hh : h ∈ ConstGapCircuits.localClifford (ConstGapCircuits.edgeSupport n j)) :
    ∃ g : Clifford.normalizer 2,
      qm (h.val : ConstGapCircuits.Mat n) = edgeLift (⟨j.val, by omega⟩ : Fin n) g.val.val := by
  classical
  set i : Fin n := ⟨j.val, by omega⟩ with hi
  have hne := nextWire_ne hn i
  have hnext : nextWire i = ⟨j.val + 1, by omega⟩ := by
    unfold nextWire
    rw [dif_pos (show i.val + 1 < n by simp only [hi]; omega)]
  let w : Fin 2 ↪ Fin n := ⟨fun a => if a.val = 0 then i else nextWire i, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact hne hab.symm
    · exact hne hab⟩
  have hrange : ∀ q, q ∈ ConstGapCircuits.edgeSupport n j ↔ q ∈ Set.range w := by
    intro q
    unfold ConstGapCircuits.edgeSupport
    rw [Finset.mem_insert, Finset.mem_singleton, ← hi, ← hnext]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rintro ⟨a, rfl⟩
      change (if a.val = 0 then i else nextWire i) = i ∨ (if a.val = 0 then i else nextWire i) = nextWire i
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  set H : QMat n := qm (h.val : ConstGapCircuits.Mat n) with hH
  have hHu : H ∈ unitaryGroup (Qubits n) ℂ := qm_su_mem _
  have hcomm : ∀ A : QMat n,
      (∀ x y, (¬ ∀ q, q ∈ Set.range w → x q = y q) → A x y = 0) →
      (∀ x y x' y', (∀ q, q ∉ Set.range w → x q = x' q ∧ y q = y' q) →
        (∀ q, q ∈ Set.range w → x q = y q) → (∀ q, q ∈ Set.range w → x' q = y' q) →
        A x y = A x' y') → H * A = A * H := by
    intro A hA0 hA1
    have hsupp : ConstGapCircuits.supportedMatrix (ConstGapCircuits.edgeSupport n j)ᶜ (cm A) := by
      let S := (ConstGapCircuits.edgeSupport n j)ᶜ
      let ex : (S → Fin 2) → Qubits n := fun u q =>
        if hq : q ∈ S then finTwoEquiv (u ⟨q, hq⟩) else false
      refine ⟨Matrix.of fun u v => A (ex u) (ex v), fun x y => ?_⟩
      have hS : ∀ q, q ∉ S ↔ q ∈ Set.range w := fun q => by
        rw [← hrange]; simp [S]
      by_cases hxy : ∀ q, q ∉ S → x q = y q
      · rw [if_pos hxy, Matrix.of_apply]
        change A (eQ n x) (eQ n y) = _
        refine hA1 _ _ _ _ (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
        · have hq' : q ∈ S := by
            by_contra hc; exact hq ((hS q).1 hc)
          simp [ex, hq']
        · exact congrArg finTwoEquiv (hxy q ((hS q).2 hq))
        · have hq' : q ∉ S := (hS q).2 hq
          simp [ex, hq']
      · rw [if_neg hxy]
        change A (eQ n x) (eQ n y) = 0
        refine hA0 _ _ fun e => hxy fun q hq => ?_
        exact finTwoEquiv.injective (e q ((hS q).1 hq))
    have := hh (cm A) hsupp
    have := congrArg qm this
    change qm ((h.val : ConstGapCircuits.Mat n) * cm A)
      = qm (cm A * (h.val : ConstGapCircuits.Mat n)) at this
    rwa [qm_mul, qm_mul, qm_cm] at this
  set B : QMat 2 := Matrix.of fun a b => H (ext0 w a) (ext0 w b) with hB
  have hHB : H = embedOp B w := eq_embed_of_comm w H hcomm
  have hBu : B ∈ unitaryGroup (Qubits 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    apply embed_inj w
    rw [embedOp_mul_eq, ← embedOp_star, ← hHB, mem_unitaryGroup_iff.1 hHu, embedOp_one]
  have hnorm : h.val ∈ Subgroup.normalizer (ConstGapCircuits.specialPauliSet n) := h.2
  rw [Subgroup.mem_set_normalizer_iff] at hnorm
  have lift : ∀ M : QMat 2, IsPG M → ∃ p : ConstGapCircuits.SU n,
      qm (p : ConstGapCircuits.Mat n) = embedOp M w := by
    intro M hM
    have hPG := embed_PG w hM
    have hmem : cm (embedOp M w) ∈ specialUnitaryGroup (ConstGapCircuits.Qubits n) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      exact ⟨cm_mem_unitary hPG.mem_unitary, by rw [det_cm, det_PG hn hPG]⟩
    exact ⟨⟨_, hmem⟩, qm_cm _⟩
  have nz : ∀ (C : QMat 2) (M : QMat 2), C ∈ unitaryGroup (Qubits 2) ℂ → IsPG M →
      C * M * Cᴴ ≠ 0 := by
    intro C M hC hM h0
    have h1 : C * M * Cᴴ ∈ unitaryGroup (Qubits 2) ℂ :=
      mul_mem (mul_mem hC hM.mem_unitary) (Unitary.star_mem hC)
    rw [h0, mem_unitaryGroup_iff, zero_mul] at h1
    exact zero_ne_one h1
  have p1 : Pres B := by
    intro M hM
    refine PG_of_embed w (nz B M hBu hM) ?_
    obtain ⟨p, hp⟩ := lift M hM
    have hps : p ∈ ConstGapCircuits.specialPauliSet n := by
      rw [mem_special_iff, hp]; exact embed_PG w hM
    have := (hnorm p).1 hps
    rw [mem_special_iff, Submonoid.coe_mul, Submonoid.coe_mul, su_inv_coe, qm_mul, qm_mul, qm_star,
      hp, ← hH, hHB] at this
    rwa [embedOp_mul_eq, embedOp_mul_eq, ← star_eq_conjTranspose B, ← embedOp_star,
      star_eq_conjTranspose]
  have p2 : Pres Bᴴ := by
    intro M hM
    refine PG_of_embed w (nz Bᴴ M (Unitary.star_mem hBu) hM) ?_
    obtain ⟨p, hp⟩ := lift M hM
    have hps : p ∈ ConstGapCircuits.specialPauliSet n := by
      rw [mem_special_iff, hp]; exact embed_PG w hM
    have hq : h.val⁻¹ * p * h.val ∈ ConstGapCircuits.specialPauliSet n := by
      refine (hnorm _).2 ?_
      have : h.val * (h.val⁻¹ * p * h.val) * h.val⁻¹ = p := by group
      rw [this]; exact hps
    rw [mem_special_iff, Submonoid.coe_mul, Submonoid.coe_mul, su_inv_coe, qm_mul, qm_mul, qm_star,
      hp, ← hH, hHB] at hq
    rw [conjTranspose_conjTranspose, embedOp_mul_eq, embedOp_mul_eq, ← star_eq_conjTranspose B,
      ← embedOp_star, star_eq_conjTranspose]
    exact hq
  refine ⟨⟨⟨B, hBu⟩, (mem_normalizer_iff' _).2 ⟨p1, p2⟩⟩, ?_⟩
  show H = edgeLift i B
  rw [hHB]
  ext x y
  simp only [embedOp, Matrix.of_apply, edgeLift]
  have hc : (∀ a : Fin n, a ∉ Set.range w → x a = y a) ↔
      (∀ q, q ≠ i → q ≠ nextWire i → x q = y q) := by
    constructor
    · intro h q h1 h2
      refine h q ?_
      rintro ⟨a, ha⟩
      change (if a.val = 0 then i else nextWire i) = q at ha
      split_ifs at ha
      · exact h1 ha.symm
      · exact h2 ha.symm
    · intro h q hq
      exact h q (fun e => hq ⟨0, by rw [e]; rfl⟩) (fun e => hq ⟨1, by rw [e]; rfl⟩)
  have hx : ∀ x : Qubits n, x ∘ w = fun a : Fin 2 => if a.val = 0 then x i else x (nextWire i) := by
    intro x
    funext a
    change x (if a.val = 0 then i else nextWire i) = _
    split_ifs <;> rfl
  rw [hx, hx]
  exact if_congr hc rfl rfl

end QuantumHMMR.Dev.L42
end
end

section
/-! Operator-theoretic facts used for Lemma 4.2: averages over compact groups, a quantum union
bound, and the translation of a spectral gap to vectors. -/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal

namespace QuantumHMMR.Dev.L42

section Proj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure IsProj (P : E →L[ℂ] E) : Prop where
  symm : ∀ u v : E, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ
  idem : ∀ v, P (P v) = P v

lemma IsProj.orth {P : E →L[ℂ] E} (h : IsProj P) (u v : E) : ⟪P u, v - P v⟫_ℂ = 0 := by
  rw [h.symm, map_sub, h.idem, sub_self, inner_zero_right]

lemma IsProj.pyth {P : E →L[ℂ] E} (h : IsProj P) (v : E) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  have := norm_add_sq (𝕜 := ℂ) (P v) (v - P v)
  rw [add_sub_cancel, h.orth] at this
  simpa using this

lemma IsProj.re_inner {P : E →L[ℂ] E} (h : IsProj P) (v : E) :
    (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2 := by
  rw [← h.idem v, ← h.symm, h.idem]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P v)

/-- The distance to the range is attained at the projection. -/
lemma IsProj.dist_le {P : E →L[ℂ] E} (h : IsProj P) (v y : E) (hy : P y = y) :
    ‖v - P v‖ ≤ ‖v - y‖ := by
  have h1 := h.pyth (v - y)
  have e : v - y - P (v - y) = v - P v := by rw [map_sub, hy]; abel
  rw [e] at h1
  have h2 : ‖v - P v‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by nlinarith [sq_nonneg ‖P (v - y)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Quantum union bound. -/
lemma union_aux (L : List (E →L[ℂ] E)) (hL : ∀ P ∈ L, IsProj P) (v : E) :
    ‖v - L.prod v‖ ^ 2 + (‖v‖ ^ 2 - ‖L.prod v‖ ^ 2) / 2
      ≤ 2 * (L.map fun P => ‖v - P v‖ ^ 2).sum := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have hP : IsProj P := hL P (by simp)
    have ih' := ih fun Q hQ => hL Q (by simp [hQ])
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    change ‖v - P (L.prod v)‖ ^ 2 + (‖v‖ ^ 2 - ‖P (L.prod v)‖ ^ 2) / 2 ≤ _
    set w := L.prod v with hw
    set d := w - P w with hd
    have h1 : ‖w‖ ^ 2 = ‖P w‖ ^ 2 + ‖d‖ ^ 2 := hP.pyth w
    have h2 : (⟪w, d⟫_ℂ).re = ‖d‖ ^ 2 := by
      have e : w = P w + d := by rw [hd]; abel
      conv_lhs => arg 1; arg 2; rw [e]
      rw [inner_add_left, hP.orth, zero_add]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) d
    have h3 : ‖v - P w‖ ^ 2 = ‖v - w‖ ^ 2 + 2 * (⟪v - w, d⟫_ℂ).re + ‖d‖ ^ 2 := by
      have e : v - P w = (v - w) + d := by rw [hd]; abel
      rw [e]
      exact norm_add_sq (𝕜 := ℂ) (v - w) d
    have h4 : ⟪v, d⟫_ℂ = ⟪v - P v, d⟫_ℂ := by
      have : ⟪P v, d⟫_ℂ = 0 := hP.orth v w
      rw [inner_sub_left, this, sub_zero]
    have h5 : (⟪v, d⟫_ℂ).re ≤ ‖v - P v‖ * ‖d‖ := by
      rw [h4]
      exact re_inner_le_norm (𝕜 := ℂ) _ _
    rw [inner_sub_left, Complex.sub_re, h2] at h3
    nlinarith [sq_nonneg (‖v - P v‖ - ‖d‖ / 2)]

lemma union_bound (L : List (E →L[ℂ] E)) (hL : ∀ P ∈ L, IsProj P) (v : E) :
    ‖v‖ ^ 2 - ‖L.prod v‖ ^ 2 ≤ 4 * (L.map fun P => ‖v - P v‖ ^ 2).sum := by
  have := union_aux L hL v
  nlinarith [sq_nonneg ‖v - L.prod v‖]

/-- A symmetric operator with bounded quadratic form is bounded. -/
lemma norm_le_of_form (A : E →L[ℂ] E) (hA : ∀ u v : E, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) (c : ℝ)
    (hc : 0 < c) (h : ∀ x : E, |(⟪x, A x⟫_ℂ).re| ≤ c * ‖x‖ ^ 2) (x : E) : ‖A x‖ ≤ c * ‖x‖ := by
  set u : E := ((c⁻¹ : ℝ) : ℂ) • A x with hu
  have hnu : ‖u‖ = c⁻¹ * ‖A x‖ := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  have key : (⟪u + x, A (u + x)⟫_ℂ).re - (⟪u - x, A (u - x)⟫_ℂ).re = 4 * (c⁻¹ * ‖A x‖ ^ 2) := by
    have h1 : (⟪u, A x⟫_ℂ).re = c⁻¹ * ‖A x‖ ^ 2 := by
      rw [hu, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      congr 1
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (A x)
    have h2 : (⟪x, A u⟫_ℂ).re = (⟪u, A x⟫_ℂ).re := by
      rw [← hA, ← inner_conj_symm, Complex.conj_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re]
    rw [h2, h1]
    ring
  have h3 := (abs_le.1 (h (u + x))).2
  have h4 := (abs_le.1 (h (u - x))).1
  have h5 := parallelogram_law_with_norm ℂ u x
  have h6 : 4 * (c⁻¹ * ‖A x‖ ^ 2) ≤ c * (2 * ((c⁻¹ * ‖A x‖) ^ 2 + ‖x‖ ^ 2)) := by
    have e : ‖u + x‖ ^ 2 + ‖u - x‖ ^ 2 = 2 * ((c⁻¹ * ‖A x‖) ^ 2 + ‖x‖ ^ 2) := by
      rw [← hnu]
      linear_combination h5
    rw [← e, ← key]
    linarith
  have h7 : ‖A x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    have e : c * (2 * ((c⁻¹ * ‖A x‖) ^ 2 + ‖x‖ ^ 2))
        = 2 * (c⁻¹ * ‖A x‖ ^ 2) + 2 * (c * ‖x‖ ^ 2) := by
      field_simp
    rw [e] at h6
    have h8 : c⁻¹ * ‖A x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h9
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).1 h7

end Proj

/-! ### Averages over compact groups -/

section Group

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]

structure IsURep (σ : K →* (E →L[ℂ] E)) : Prop where
  cont : Continuous σ
  adj : ∀ (g : K) (u v : E), ⟪σ g u, v⟫_ℂ = ⟪u, σ g⁻¹ v⟫_ℂ

variable {σ : K →* (E →L[ℂ] E)}

lemma rep_mul (g h : K) (v : E) : σ g (σ h v) = σ (g * h) v := by rw [map_mul]; rfl

lemma rep_inv_apply (g : K) (v : E) : σ g⁻¹ (σ g v) = v := by
  rw [rep_mul, inv_mul_cancel, map_one]; rfl

def avg (σ : K →* (E →L[ℂ] E)) : E →L[ℂ] E := ∫ g, σ g ∂ConstGapCircuits.haarProbability

instance : (ConstGapCircuits.haarProbability (G := K)).IsMulLeftInvariant := by
  unfold ConstGapCircuits.haarProbability
  infer_instance

lemma IsURep.integrable (h : IsURep σ) (μ : Measure K) [IsFiniteMeasure μ] : Integrable σ μ :=
  h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma IsURep.integrable_apply (h : IsURep σ) (μ : Measure K) [IsFiniteMeasure μ] (v : E) :
    Integrable (fun g => σ g v) μ :=
  (h.cont.clm_apply continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma IsURep.int_apply (h : IsURep σ) (μ : Measure K) [IsFiniteMeasure μ] (v : E) :
    (∫ g, σ g ∂μ) v = ∫ g, σ g v ∂μ :=
  ContinuousLinearMap.integral_apply (h.integrable μ) v

lemma avg_invariant (h : IsURep σ) (g : K) (v : E) : σ g (avg σ v) = avg σ v := by
  unfold avg
  rw [h.int_apply, ← (σ g).integral_comp_comm (h.integrable_apply _ v)]
  simp only [rep_mul]
  exact integral_mul_left_eq_self (μ := ConstGapCircuits.haarProbability) (fun k => σ k v) g

lemma avg_fixed (h : IsURep σ) (v : E) (hv : ∀ g, σ g v = v) : avg σ v = v := by
  unfold avg
  rw [h.int_apply]
  simp [hv]

lemma avg_inner (h : IsURep σ) (x v : E) (hx : ∀ g, σ g x = x) :
    ⟪x, avg σ v⟫_ℂ = ⟪x, v⟫_ℂ := by
  unfold avg
  rw [h.int_apply, ← integral_inner (h.integrable_apply _ v)]
  have : ∀ g, ⟪x, σ g v⟫_ℂ = ⟪x, v⟫_ℂ := by
    intro g
    have := h.adj g⁻¹ x v
    rw [inv_inv, hx] at this
    exact this.symm
  simp [this]

lemma avg_proj (h : IsURep σ) : IsProj (avg σ) := by
  refine ⟨fun u v => ?_, fun v => avg_fixed h _ fun g => avg_invariant h g v⟩
  rw [← avg_inner h (avg σ u) v (fun g => avg_invariant h g u), ← inner_conj_symm,
    avg_inner h (avg σ v) u (fun g => avg_invariant h g v), inner_conj_symm]

lemma avg_dist (h : IsURep σ) (v : E) (B : ℝ) (hB : ∀ g, ‖v - σ g v‖ ≤ B) :
    ‖v - avg σ v‖ ≤ B := by
  have e : v - avg σ v = ∫ g, (v - σ g v) ∂ConstGapCircuits.haarProbability := by
    rw [integral_sub (integrable_const _) (h.integrable_apply _ v)]
    unfold avg
    rw [h.int_apply]
    simp
  rw [e]
  refine (norm_integral_le_of_norm_le_const (C := B) (Filter.Eventually.of_forall hB)).trans ?_
  simp

instance closedSubgroupCompact (H : ClosedSubgroup K) : CompactSpace H :=
  isCompact_iff_compactSpace.mp H.isClosed'.isCompact

instance closedSubgroupCompact' (H : ClosedSubgroup K) : CompactSpace H.toSubgroup :=
  isCompact_iff_compactSpace.mp H.isClosed'.isCompact

lemma haarOn_integral (h : IsURep σ) (H : ClosedSubgroup K) :
    ∫ g, σ g ∂ConstGapCircuits.haarOn H = avg (σ.comp H.toSubgroup.subtype) := by
  unfold ConstGapCircuits.haarOn avg
  rw [integral_map]
  · rfl
  · exact (continuous_subtype_val : Continuous ((↑) : H → K)).measurable.aemeasurable
  · exact h.cont.aestronglyMeasurable_of_compactSpace

lemma IsURep.restrict (h : IsURep σ) (H : ClosedSubgroup K) :
    IsURep (σ.comp H.toSubgroup.subtype) :=
  ⟨h.cont.comp continuous_subtype_val, fun g u v => h.adj g.val u v⟩

variable [SecondCountableTopology K]

lemma mconv_integral (h : IsURep σ) (μ ν : Measure K) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∫ g, σ g ∂(μ.mconv ν) = (∫ g, σ g ∂μ) * (∫ g, σ g ∂ν) := by
  unfold Measure.mconv
  rw [integral_map continuous_mul.measurable.aemeasurable
    h.cont.aestronglyMeasurable]
  have hi : Integrable (fun p : K × K => σ (p.1 * p.2)) (μ.prod ν) :=
    (h.cont.comp continuous_mul).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  have e1 : ∀ x : K, ∫ y, σ (x * y) ∂ν = σ x * ∫ y, σ y ∂ν := by
    intro x
    rw [show (fun y => σ (x * y)) = fun y => ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (σ x) (σ y) by
      funext y; rw [map_mul]; rfl]
    rw [(ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (σ x)).integral_comp_comm (h.integrable ν)]
    rfl
  simp only [e1]
  exact ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (∫ y, σ y ∂ν)).integral_comp_comm
    (h.integrable μ)

lemma foldl_integral (h : IsURep σ) (L : List (Measure K)) (hL : ∀ μ ∈ L, IsProbabilityMeasure μ)
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ∫ g, σ g ∂(L.foldl Measure.mconv ν)
      = (∫ g, σ g ∂ν) * (L.map fun μ => ∫ g, σ g ∂μ).prod := by
  induction L generalizing ν with
  | nil => simp
  | cons μ L ih =>
    have := hL μ (by simp)
    have : IsProbabilityMeasure (ν.mconv μ) := by
      unfold Measure.mconv
      exact Measure.isProbabilityMeasure_map continuous_mul.measurable.aemeasurable
    rw [List.foldl_cons, ih (fun ρ hρ => hL ρ (by simp [hρ])), mconv_integral h, List.map_cons,
      List.prod_cons, mul_assoc]

lemma product_integral (h : IsURep σ) (L : List (Measure K))
    (hL : ∀ μ ∈ L, IsProbabilityMeasure μ) :
    ∫ g, σ g ∂(ConstGapCircuits.measureProduct L) = (L.map fun μ => ∫ g, σ g ∂μ).prod := by
  unfold ConstGapCircuits.measureProduct
  rw [foldl_integral h L hL, integral_dirac' _ _ h.cont.stronglyMeasurable, map_one, one_mul]

end Group

/-! ### From a spectral gap to vectors -/

section Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]

abbrev Φ : Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

lemma Φ_apply (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Φ A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

lemma Φ_inner (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪Φ A u, v⟫_ℂ = ⟪u, Φ Aᴴ v⟫_ℂ := by
  have : (Φ Aᴴ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = star (Φ A) := by
    rw [← map_star]; rfl
  rw [this, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma Φ_isURep (σm : K →* Matrix ι ι ℂ) (hc : Continuous σm) (hs : ∀ g, (σm g)ᴴ = σm g⁻¹) :
    IsURep ((Φ.toRingEquiv.toRingHom.toMonoidHom).comp σm) := by
  constructor
  · let L : Matrix ι ι ℂ →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      { toFun := fun A => Φ A
        map_add' := fun A B => map_add _ A B
        map_smul' := fun c A => map_smul _ c A }
    exact L.continuous_of_finiteDimensional.comp hc
  · intro g u v
    change ⟪Φ (σm g) u, v⟫_ℂ = ⟪u, Φ (σm g⁻¹) v⟫_ℂ
    rw [Φ_inner, hs]

def emom (σm : K → Matrix ι ι ℂ) (ν : Measure K) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ∫ g, σm g x y ∂ν

lemma Φ_emom (σm : K → Matrix ι ι ℂ) (hc : Continuous σm) (ν : Measure K) [IsFiniteMeasure ν] :
    Φ (emom σm ν) = ∫ g, Φ (σm g) ∂ν := by
  let L : (ι → ι → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := fun f => Φ (Matrix.of f)
      map_add' := fun A B => map_add Φ (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A => map_smul Φ c (Matrix.of A) }
  have hc' : ∀ x y, Continuous fun g => σm g x y := fun x y =>
    (continuous_apply y).comp ((continuous_apply x).comp hc)
  have hint : ∀ x y, Integrable (fun g => σm g x y) ν := fun x y =>
    (hc' x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun g => (fun x y => σm g x y : ι → ι → ℂ)) ν :=
    Integrable.of_eval fun x => Integrable.of_eval fun y => hint x y
  have h := (LinearMap.toContinuousLinearMap L).integral_comp_comm hf
  have e : (∫ g, (fun x y => σm g x y : ι → ι → ℂ) ∂ν) = fun x y => ∫ g, σm g x y ∂ν := by
    funext x y
    rw [eval_integral (fun x => Integrable.of_eval fun y => hint x y),
      eval_integral (fun y => hint x y)]
  rw [e] at h
  exact h.symm

open scoped Matrix.Norms.L2Operator in
lemma moment_entry (ν : Measure K) [IsFiniteMeasure ν] (ρ : ConstGapCircuits.UnitaryRep K)
    (i j : Fin ρ.dim) :
    ConstGapCircuits.moment ν ρ i j
      = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) i j ∂ν := by
  let L : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Continuous fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
    continuous_subtype_val.comp ρ.continuous_hom
  have hf : Integrable (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ((LinearMap.toContinuousLinearMap L).integral_comp_comm hf).symm

/-- A lower bound on the spectral gap gives a norm bound in any unitary representation. -/
lemma gap_vec (σm : K →* Matrix ι ι ℂ) (hc : Continuous σm) (hs : ∀ g, (σm g)ᴴ = σm g⁻¹)
    (ν : Measure K) [IsFiniteMeasure ν] (c : ℝ) (hc0 : 0 < c)
    (hgap : c ≤ ConstGapCircuits.spectralGap ν) (v : EuclideanSpace ℂ ι) :
    ‖(∫ g, Φ (σm g) ∂ν) v - (∫ g, Φ (σm g) ∂ConstGapCircuits.haarProbability) v‖
      ≤ (1 - c) * ‖v‖ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hunit : ∀ g, (σm g).submatrix e.symm e.symm
      ∈ Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, hs, ← map_mul, mul_inv_cancel, map_one,
      Matrix.submatrix_one_equiv]
  let ρ : ConstGapCircuits.UnitaryRep K :=
    { dim := Fintype.card ι
      hom :=
        { toFun := fun g => ⟨(σm g).submatrix e.symm e.symm, hunit g⟩
          map_one' := by
            apply Subtype.ext
            change (σm 1).submatrix e.symm e.symm = 1
            rw [map_one, Matrix.submatrix_one_equiv]
          map_mul' := fun a b => by
            apply Subtype.ext
            change (σm (a * b)).submatrix e.symm e.symm
              = (σm a).submatrix e.symm e.symm * (σm b).submatrix e.symm e.symm
            rw [map_mul, Matrix.submatrix_mul_equiv] }
      continuous_hom := (hc.matrix_submatrix _ _).subtype_mk _ }
  have h1 : c ≤ ConstGapCircuits.repGap ν ρ := by
    unfold ConstGapCircuits.spectralGap at hgap
    by_cases hb : BddBelow (Set.range fun ρ => ConstGapCircuits.repGap ν ρ)
    · exact hgap.trans (ciInf_le hb ρ)
    · rw [Real.iInf_of_not_bddBelow hb] at hgap
      exact absurd hgap (not_le.2 hc0)
  have h2 : ConstGapCircuits.opNorm
      (ConstGapCircuits.moment ν ρ - ConstGapCircuits.invariantProjector ρ) ≤ 1 - c := by
    unfold ConstGapCircuits.repGap ConstGapCircuits.essentialNorm at h1
    linarith
  have hm : ∀ (μ : Measure K) [IsFiniteMeasure μ],
      ConstGapCircuits.moment μ ρ = (emom σm μ).submatrix e.symm e.symm := by
    intro μ _
    ext i j
    rw [moment_entry]
    rfl
  have : IsFiniteMeasure (ConstGapCircuits.haarProbability (G := K)) := inferInstance
  unfold ConstGapCircuits.invariantProjector at h2
  rw [hm ν, hm ConstGapCircuits.haarProbability] at h2
  rw [← Φ_emom σm hc, ← Φ_emom σm hc, ← _root_.sub_apply, ← map_sub]
  set X := emom σm ν - emom σm ConstGapCircuits.haarProbability with hX
  have hsub : (emom σm ν).submatrix e.symm e.symm
      - (emom σm ConstGapCircuits.haarProbability).submatrix e.symm e.symm
      = X.submatrix e.symm e.symm := rfl
  rw [hsub] at h2
  let w : EuclideanSpace ℂ (Fin (Fintype.card ι)) := WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have nrm : ∀ f : ι → ℂ, ‖(WithLp.toLp 2 (f ∘ e.symm) : EuclideanSpace ℂ (Fin (Fintype.card ι)))‖
      = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ := by
    intro f
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp e.symm (fun i => ‖f i‖ ^ 2)
  have hw : Matrix.toEuclideanCLM (n := Fin (Fintype.card ι)) (𝕜 := ℂ) (X.submatrix e.symm e.symm) w
      = WithLp.toLp 2 ((X *ᵥ v.ofLp) ∘ e.symm) := by
    rw [show Matrix.toEuclideanCLM (n := Fin (Fintype.card ι)) (𝕜 := ℂ) (X.submatrix e.symm e.symm) w
      = WithLp.toLp 2 ((X.submatrix e.symm e.symm) *ᵥ (v.ofLp ∘ e.symm)) from rfl]
    rw [Matrix.submatrix_mulVec_equiv]
    congr 2
    rw [Equiv.symm_symm]
    congr 1
    funext i
    simp
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 w
  rw [hw, nrm, nrm] at h3
  exact h3

end Gap

end QuantumHMMR.Dev.L42
end
end

section
noncomputable section

set_option linter.unusedSectionVars false

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.L42

open QuantumHMMR.Dev.Mom QuantumHMMR.Dev.Eq20

variable {n t : ℕ}

/-! ### Fixed vectors of moment operators -/

lemma moment_fix {μ : Measure (QMat n)} (h : Good μ) (v : Idx n t → ℂ)
    (hv : ∀ᵐ U ∂μ, momentRep t U *ᵥ v = v) : balancedUnitaryMoment μ t *ᵥ v = v := by
  have := h.1
  funext x
  have h1 : (balancedUnitaryMoment μ t *ᵥ v) x = ∫ U, (momentRep t U *ᵥ v) x ∂μ := by
    simp only [Matrix.mulVec, dotProduct, moment_apply]
    rw [integral_finsetSum _ fun z _ => (h.integrable x z).mul_const _]
    simp only [integral_mul_const]
  rw [h1, integral_congr_ae (g := fun _ => v x)]
  · simp
  · filter_upwards [hv] with U hU
    rw [hU]

lemma haar_fix (v : Idx n t → ℂ)
    (hv : ∀ U ∈ unitaryGroup (Qubits n) ℂ, momentRep t U *ᵥ v = v) :
    balancedUnitaryMoment (haarLaw n) t *ᵥ v = v := by
  refine moment_fix good_haar v ?_
  filter_upwards [(good_haar (n := n)).2] with U hU
  exact hv U hU

section Cl

variable [Fintype (Clifford.ProjectiveGroup n)]

lemma clifford_fix (v : Idx n t → ℂ)
    (hv : ∀ C : Clifford.normalizer n, momentRep t C.val.val *ᵥ v = v) :
    balancedUnitaryMoment (cliffordLaw n) t *ᵥ v = v := by
  refine moment_fix good_clifford v ?_
  rw [cliffordLaw_eq, ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun C _ => ?_
  have h : (Clifford.representative C).val.val ∉ {a : QMat n | ¬ momentRep t a *ᵥ v = v} :=
    fun h => h (hv _)
  have hcl : IsClosed {a : QMat n | momentRep t a *ᵥ v = v} := by
    refine isClosed_eq ?_ continuous_const
    refine continuous_pi fun x => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun y _ => (continuous_momentRep_apply x y).mul continuous_const
  have hm : MeasurableSet {a : QMat n | ¬ momentRep t a *ᵥ v = v} := hcl.measurableSet.compl
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h, smul_zero]

lemma clifford_fixed_iff (v : Idx n t → ℂ) :
    balancedUnitaryMoment (cliffordLaw n) t *ᵥ v = v ↔
      ∀ C : Clifford.normalizer n, momentRep t C.val.val *ᵥ v = v := by
  refine ⟨fun h C => ?_, clifford_fix v⟩
  conv_lhs => rw [← h]
  rw [mulVec_mulVec, momentRep_mul_clifford, h]

end Cl

lemma haar_fixed_iff (v : Idx n t → ℂ) :
    balancedUnitaryMoment (haarLaw n) t *ᵥ v = v ↔
      ∀ U ∈ unitaryGroup (Qubits n) ℂ, momentRep t U *ᵥ v = v := by
  refine ⟨fun h U hU => ?_, haar_fix v⟩
  conv_lhs => rw [← h]
  rw [mulVec_mulVec, momentRep_mul_haar hU, h]

/-! ### The rank, through the Clifford commutant -/

section Rank

open QAlgorithms.Papers.Independent.Extend50.P30

abbrev fR (n : ℕ) : Qubits n ≃ ResidueRegister 2 n :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) (finTwoEquiv.symm : Bool ≃ ZMod 2)

lemma fR_apply (z : Qubits n) (j : Fin n) : fR n z j = bz (z j) := by
  change (finTwoEquiv.symm (z j) : ZMod 2) = bz (z j)
  cases z j <;> rfl

lemma weylPhase_two : weylPhase 2 = Complex.I := by
  unfold weylPhase
  rw [show (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  ring

lemma weylRoot_two : weylRoot 2 = -1 := by
  unfold weylRoot
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma neg_one_pow_val (p a : ZMod 2) : (-1 : ℂ) ^ (p.val * a.val) = sgn (p * a) := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases z2 p with rfl | rfl <;> rcases z2 a with rfl | rfl <;> simp [sgn, h1]

lemma weyl_eq (p q : ResidueRegister 2 n) :
    ∃ c : ℂ, c ^ 4 = 1 ∧
      (cyclicWeyl 2 n (p, q)).submatrix (fR n) (fR n) = c • W ((q, p) : Lab n) := by
  set N : ℕ := ∑ j, (p j).val * (q j).val with hN
  set s : ℂ := ∏ j, sgn (p j * q j) with hs
  set c : ℂ := Complex.I ^ (-(N : ℤ)) * s / kap ((q, p) : Lab n) with hc
  refine ⟨c, ?_, ?_⟩
  · have h1 : (Complex.I ^ (-(N : ℤ))) ^ 4 = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_pow, ipow_pow, inv_one]
    rw [hc, div_pow, mul_pow, h1, hs, prodsgn_pow, kap_pow]
    norm_num
  ext y z
  have hcond : fR n y = fR n z + q ↔ y = shift q z := by
    rw [← cond_iff, funext_iff]
    refine forall_congr' fun j => ?_
    rw [Pi.add_apply, fR_apply, fR_apply]
  rw [submatrix_apply, Matrix.smul_apply, W_apply]
  unfold cyclicWeyl
  dsimp only
  by_cases h : y = shift q z
  · rw [if_pos (hcond.2 h), if_pos h, weylPhase_two, weylRoot_two, smul_eq_mul]
    have e : (-1 : ℂ) ^ (∑ j, (p j).val * (fR n y j).val) = s * chi p z := by
      rw [← Finset.prod_pow_eq_pow_sum, hs]
      unfold chi
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have : fR n y j = bz (z j) + q j := by
        rw [hcond.2 h, Pi.add_apply, fR_apply]
      refine (neg_one_pow_val (p j) (fR n y j)).trans ?_
      rw [this, mul_add, sgn_add, mul_comm]
    refine (congrArg₂ (· * ·) rfl e).trans ?_
    rw [hc, ← hN]
    field_simp [kap_ne ((q, p) : Lab n)]
  · rw [if_neg (mt hcond.1 h), if_neg h, smul_zero]

lemma mem_cyclic_iff (M : QuditOperator 2 n) :
    M ∈ cyclicPauliGroup 2 n ↔ IsPG (M.submatrix (fR n) (fR n)) := by
  have hmod : phaseModulus 2 = 4 := rfl
  unfold cyclicPauliGroup
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k, p, q⟩, _, rfl⟩
    obtain ⟨c, hc, e⟩ := weyl_eq p q
    have e' : (weylPhase 2 ^ k • cyclicWeyl 2 n (p, q)).submatrix (fR n) (fR n)
        = weylPhase 2 ^ k • (c • W ((q, p) : Lab n)) := by
      rw [← e]; rfl
    rw [e', weylPhase_two]
    exact ((IsPG_W _).smul hc).smul (ipow_pow k)
  · rintro ⟨r, ⟨q, p⟩, hr, e⟩
    obtain ⟨c, hc, ew⟩ := weyl_eq p q
    have hc0 : c ≠ 0 := fun h => by rw [h] at hc; norm_num at hc
    obtain ⟨k, hk⟩ := root_ipow (r := r / c) (by rw [div_pow, hr, hc, div_one])
    refine ⟨⟨k.val, p, q⟩, Finset.mem_product.2 ⟨Finset.mem_range.2 (by rw [hmod]; exact k.isLt),
      Finset.mem_univ _⟩, ?_⟩
    dsimp only
    rw [weylPhase_two, ← hk]
    have : ((r / c) • cyclicWeyl 2 n (p, q)).submatrix (fR n) (fR n)
        = M.submatrix (fR n) (fR n) := by
      rw [e, show ((r / c) • cyclicWeyl 2 n (p, q)).submatrix (fR n) (fR n)
        = (r / c) • (cyclicWeyl 2 n (p, q)).submatrix (fR n) (fR n) from rfl, ew, smul_smul,
        div_mul_cancel₀ _ hc0]
    have := congrArg (fun X : QMat n => X.submatrix (fR n).symm (fR n).symm) this
    simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using this

abbrev toR (A : QMat n) : QuditOperator 2 n := A.submatrix (fR n).symm (fR n).symm

lemma toR_back (A : QMat n) : (toR A).submatrix (fR n) (fR n) = A := by
  simp only [toR, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

lemma back_toR (A : QuditOperator 2 n) : toR (A.submatrix (fR n) (fR n)) = A := by
  simp only [toR, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

lemma toR_mul (A B : QMat n) : toR (A * B) = toR A * toR B := by
  unfold toR; rw [submatrix_mul_equiv]

lemma toR_star (A : QMat n) : toR Aᴴ = (toR A)ᴴ := (conjTranspose_submatrix _ _ _).symm

lemma isClifford_toR (C : Clifford.normalizer n) : IsClifford (toR (C.val.val)) := by
  set U : QMat n := C.val.val with hU
  have hUu : U ∈ unitaryGroup (Qubits n) ℂ := C.val.2
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hUu
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hUu
  obtain ⟨p1, p2⟩ := (mem_normalizer_iff' C.val).1 C.2
  rw [← hU] at p1 p2
  have toR_one : toR (1 : QMat n) = 1 := submatrix_one_equiv _
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← toR_star, ← toR_mul, h2, toR_one]
  · apply Finset.Subset.antisymm
    · intro X hX
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hX
      rw [mem_cyclic_iff] at hP ⊢
      have e : toR U * P * (toR U)ᴴ = toR (U * P.submatrix (fR n) (fR n) * Uᴴ) := by
        rw [toR_mul, toR_mul, toR_star, back_toR]
      rw [e, toR_back]
      exact p1 _ hP
    · intro X hX
      rw [mem_cyclic_iff] at hX
      refine Finset.mem_image.2 ⟨toR (Uᴴ * X.submatrix (fR n) (fR n) * U), ?_, ?_⟩
      · rw [mem_cyclic_iff, toR_back]
        have := p2 _ hX
        rwa [conjTranspose_conjTranspose] at this
      · rw [← toR_star, ← toR_mul]
        conv_rhs => rw [← back_toR X]
        rw [← toR_mul]
        congr 1
        simp only [← Matrix.mul_assoc]
        rw [h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma of_isClifford (U' : QuditOperator 2 n) (h : IsClifford U') :
    ∃ C : Clifford.normalizer n, toR (C.val.val) = U' := by
  obtain ⟨hu, himg⟩ := h
  set U : QMat n := U'.submatrix (fR n) (fR n) with hU
  have h1' : U'ᴴ * U' = 1 := mem_unitaryGroup_iff'.1 hu
  have hUu : U ∈ unitaryGroup (Qubits n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU, conjTranspose_submatrix,
      submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hu,
      submatrix_one_equiv]
  have hUR : toR U = U' := back_toR U'
  have p1 : Pres U := by
    intro M hM
    have hm : toR M ∈ cyclicPauliGroup 2 n := by rwa [mem_cyclic_iff, toR_back]
    have : U' * toR M * U'ᴴ ∈ cyclicPauliGroup 2 n := by
      have h := Finset.mem_image_of_mem (fun P => U' * P * U'ᴴ) hm
      rwa [himg] at h
    rw [← hUR, ← toR_star, ← toR_mul, ← toR_mul, mem_cyclic_iff, toR_back] at this
    exact this
  have p2 : Pres Uᴴ := by
    intro M hM
    have hm : toR M ∈ cyclicPauliGroup 2 n := by rwa [mem_cyclic_iff, toR_back]
    rw [← himg] at hm
    obtain ⟨P, hP, e⟩ := Finset.mem_image.1 hm
    have e2 : U'ᴴ * toR M * U' = P := by
      rw [← e]
      simp only [← Matrix.mul_assoc]
      rw [h1', Matrix.one_mul, Matrix.mul_assoc, h1', Matrix.mul_one]
    have : U'ᴴ * toR M * U' ∈ cyclicPauliGroup 2 n := by rw [e2]; exact hP
    rw [← hUR, ← toR_star, ← toR_mul, ← toR_mul, mem_cyclic_iff, toR_back] at this
    rwa [conjTranspose_conjTranspose]
  exact ⟨⟨⟨U, hUu⟩, (mem_normalizer_iff' _).2 ⟨p1, p2⟩⟩, hUR⟩

lemma qtp_star (U : QMat n) : qubitTensorPower t Uᴴ = (qubitTensorPower t U)ᴴ := by
  ext x y
  simp only [qubitTensorPower, conjTranspose_apply, star_prod]

lemma momentRep_mulVec (U : QMat n) (v : Idx n t → ℂ) (x : Idx n t) :
    (momentRep t U *ᵥ v) x = (qubitTensorPower t U * (Matrix.of fun a b => v (a, b))
      * (qubitTensorPower t U)ᴴ) x.1 x.2 := by
  simp only [Matrix.mulVec, dotProduct, momentRep, Matrix.of_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.star_def]
  ring

lemma fixed_iff_comm {U : QMat n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (v : Idx n t → ℂ) :
    momentRep t U *ᵥ v = v ↔
      (Matrix.of fun a b => v (a, b)) * qubitTensorPower t U
        = qubitTensorPower t U * (Matrix.of fun a b => v (a, b)) := by
  set T := qubitTensorPower t U with hT
  set V : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ := Matrix.of fun a b => v (a, b) with hV
  have h1 : Tᴴ * T = 1 := by
    rw [hT, ← qtp_star, ← qtp_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, qtp_one]
  have h2 : T * Tᴴ = 1 := by
    rw [hT, ← qtp_star, ← qtp_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU, qtp_one]
  have e : momentRep t U *ᵥ v = v ↔ T * V * Tᴴ = V := by
    constructor
    · intro h
      ext a b
      have := momentRep_mulVec U v (a, b)
      rw [h] at this
      exact this.symm
    · intro h
      funext x
      rw [momentRep_mulVec, ← hT, ← hV, h]
      rfl
  rw [e]
  constructor
  · intro h
    have := congrArg (fun X => X * T) h
    simp only [Matrix.mul_assoc] at this
    rw [h1, Matrix.mul_one] at this
    exact this.symm
  · intro h
    rw [← h, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma clifford_rank [Fintype (Clifford.ProjectiveGroup n)] (t : ℕ) (ht : 1 ≤ t) (hn : t - 1 ≤ n) :
    (balancedUnitaryMoment (cliffordLaw n) t).rank = Dt t := by
  set M := balancedUnitaryMoment (cliffordLaw n) t with hM
  have hM2 : M * M = M := clifford_proj.2
  let g : (Fin t → Qubits n) ≃ QuditCopies 2 n t := Equiv.arrowCongr (Equiv.refl (Fin t)) (fR n)
  let L : (Idx n t → ℂ) ≃ₗ[ℂ] Matrix (QuditCopies 2 n t) (QuditCopies 2 n t) ℂ :=
    { toFun := fun v => Matrix.of fun a b => v (g.symm a, g.symm b)
      invFun := fun A x => A (g x.1) (g x.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        funext x
        change v (g.symm (g x.1), g.symm (g x.2)) = v x
        rw [g.symm_apply_apply, g.symm_apply_apply]
      right_inv := fun A => by
        ext a b
        change A (g (g.symm a)) (g (g.symm b)) = A a b
        rw [g.apply_symm_apply, g.apply_symm_apply] }
  have htp : ∀ U : QMat n, QAlgorithms.Papers.Independent.Information100.P63.tensorPower t (toR U)
      = (qubitTensorPower t U).submatrix g.symm g.symm := fun U => rfl
  have key : ∀ v : Idx n t → ℂ, M *ᵥ v = v ↔ L v ∈ cliffordCommutant 2 n t := by
    intro v
    rw [hM, clifford_fixed_iff]
    set V : Matrix (Fin t → Qubits n) (Fin t → Qubits n) ℂ := Matrix.of fun a b => v (a, b) with hV
    have hLv : L v = V.submatrix g.symm g.symm := rfl
    have step : ∀ U : QMat n, U ∈ unitaryGroup (Qubits n) ℂ →
        (momentRep t U *ᵥ v = v ↔
          L v * QAlgorithms.Papers.Independent.Information100.P63.tensorPower t (toR U)
            = QAlgorithms.Papers.Independent.Information100.P63.tensorPower t (toR U) * L v) := by
      intro U hU
      rw [fixed_iff_comm hU, htp, hLv, submatrix_mul_equiv, submatrix_mul_equiv]
      constructor
      · intro h; rw [← hV] at h; rw [h]
      · intro h
        have := congrArg (fun X : Matrix (QuditCopies 2 n t) (QuditCopies 2 n t) ℂ =>
          X.submatrix g g) h
        simpa only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using this
    constructor
    · intro h U' hU'
      obtain ⟨C, rfl⟩ := of_isClifford U' hU'
      exact (step _ C.val.2).1 (h C)
    · intro h C
      exact (step _ C.val.2).2 (h _ (isClifford_toR C))
  have hrange : (LinearMap.range M.mulVecLin).map (L : (Idx n t → ℂ) →ₗ[ℂ]
      Matrix (QuditCopies 2 n t) (QuditCopies 2 n t) ℂ) = cliffordCommutant 2 n t := by
    ext A
    constructor
    · rintro ⟨v, ⟨u, rfl⟩, rfl⟩
      refine (key _).1 ?_
      rw [mulVecLin_apply, mulVec_mulVec, hM2]
    · intro hA
      refine ⟨L.symm A, ⟨L.symm A, ?_⟩, L.apply_symm_apply A⟩
      rw [mulVecLin_apply]
      refine (key _).2 ?_
      rwa [L.apply_symm_apply]
  unfold Matrix.rank
  rw [← LinearEquiv.finrank_map_eq L, hrange]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [QAlgorithms.Papers.Independent.Extend50.P30.commutantDimension 2 n t ht hn]
  rfl

end Rank

/-! ### Operators on the moment space -/

abbrev E (n t : ℕ) := EuclideanSpace ℂ (Idx n t)

def R (t : ℕ) (U : QMat n) : E n t →L[ℂ] E n t := Φ (momentRep t U)

lemma R_mul (U V : QMat n) : R t (U * V) = R t U * R t V := by
  unfold R; rw [momentRep_mul, map_mul]

lemma R_mul_apply (U V : QMat n) (v : E n t) : R t (U * V) v = R t U (R t V v) := by
  rw [R_mul]; rfl

lemma R_one : R t (1 : QMat n) = 1 := by unfold R; rw [momentRep_one, map_one]

lemma R_norm {U : QMat n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (v : E n t) : ‖R t U v‖ = ‖v‖ := by
  have h : ⟪R t U v, R t U v⟫_ℂ = ⟪v, v⟫_ℂ := by
    unfold R
    rw [Φ_inner]
    change ⟪v, (Φ (momentRep t U)ᴴ * Φ (momentRep t U)) v⟫_ℂ = _
    rw [← map_mul, ← momentRep_conjTranspose, ← momentRep_mul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hU, momentRep_one, map_one]
    rfl
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, h]

lemma R_fix_iff (U : QMat n) (v : E n t) : R t U v = v ↔ momentRep t U *ᵥ v.ofLp = v.ofLp := by
  unfold R
  rw [Φ_apply]
  constructor
  · intro h
    exact congrArg WithLp.ofLp h
  · intro h
    rw [h]

lemma Φ_fix_iff (A : Matrix (Idx n t) (Idx n t) ℂ) (v : E n t) :
    Φ A v = v ↔ A *ᵥ v.ofLp = v.ofLp := by
  rw [Φ_apply]
  constructor
  · intro h
    exact congrArg WithLp.ofLp h
  · intro h
    rw [h]

lemma Φ_isProj {A : Matrix (Idx n t) (Idx n t) ℂ} (h1 : A.IsHermitian) (h2 : A * A = A) :
    IsProj (Φ A) := by
  refine ⟨fun u v => by rw [Φ_inner, h1.eq], fun v => ?_⟩
  change (Φ A * Φ A) v = Φ A v
  rw [← map_mul, h2]

/-- `momentRep t ∘ f` as a monoid homomorphism. -/
def mhom {K : Type} [Monoid K] (t : ℕ) (f : K → QMat n) (h1 : f 1 = 1)
    (hm : ∀ a b, f (a * b) = f a * f b) : K →* Matrix (Idx n t) (Idx n t) ℂ where
  toFun g := momentRep t (f g)
  map_one' := by rw [h1, momentRep_one]
  map_mul' a b := by rw [hm, momentRep_mul]

lemma continuous_momentRep : Continuous fun U : QMat n => momentRep t U :=
  continuous_pi fun x => continuous_pi fun y => continuous_momentRep_apply x y

instance suSecond (n : ℕ) : SecondCountableTopology (ConstGapCircuits.SU n) := by
  have : SecondCountableTopology (ConstGapCircuits.Mat n) :=
    inferInstanceAs (SecondCountableTopology
      (ConstGapCircuits.Qubits n → ConstGapCircuits.Qubits n → ℂ))
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance clSecond (n : ℕ) : SecondCountableTopology (ConstGapCircuits.Cl n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

lemma continuous_qm : Continuous (qm (n := n)) :=
  continuous_id.matrix_submatrix _ _

def suHom (n t : ℕ) : ConstGapCircuits.SU n →* Matrix (Idx n t) (Idx n t) ℂ :=
  mhom t (fun s => qm (s : ConstGapCircuits.Mat n)) qm_one (fun _ _ => qm_mul _ _)

def clHom (n t : ℕ) : ConstGapCircuits.Cl n →* Matrix (Idx n t) (Idx n t) ℂ :=
  (suHom n t).comp (ConstGapCircuits.cliffordInclusion n)

lemma continuous_suHom : Continuous (suHom n t) :=
  continuous_momentRep.comp (continuous_qm.comp continuous_subtype_val)

lemma continuous_clHom : Continuous (clHom n t) :=
  continuous_suHom.comp continuous_subtype_val

lemma suHom_star (s : ConstGapCircuits.SU n) : (suHom n t s)ᴴ = suHom n t s⁻¹ := by
  change (momentRep t (qm (s : ConstGapCircuits.Mat n)))ᴴ
    = momentRep t (qm ((s⁻¹ : ConstGapCircuits.SU n) : ConstGapCircuits.Mat n))
  rw [su_inv_coe, qm_star, momentRep_conjTranspose]

lemma clHom_star (s : ConstGapCircuits.Cl n) : (clHom n t s)ᴴ = clHom n t s⁻¹ :=
  suHom_star s.val

def suRep (n t : ℕ) : ConstGapCircuits.SU n →* (E n t →L[ℂ] E n t) :=
  (Φ.toRingEquiv.toRingHom.toMonoidHom).comp (suHom n t)

def clRep (n t : ℕ) : ConstGapCircuits.Cl n →* (E n t →L[ℂ] E n t) :=
  (Φ.toRingEquiv.toRingHom.toMonoidHom).comp (clHom n t)

lemma suRep_apply (s : ConstGapCircuits.SU n) :
    suRep n t s = R t (qm (s : ConstGapCircuits.Mat n)) := rfl

lemma clRep_apply (s : ConstGapCircuits.Cl n) :
    clRep n t s = R t (qm (s.val : ConstGapCircuits.Mat n)) := rfl

lemma suRep_urep : IsURep (suRep n t) := Φ_isURep _ continuous_suHom suHom_star

lemma clRep_urep : IsURep (clRep n t) := Φ_isURep _ continuous_clHom clHom_star

/-! ### The local Clifford gap, Eq. (13) -/

lemma edgeLift_eq (hn : 2 ≤ n) (i : Fin n) :
    ∃ w : Fin 2 ↪ Fin n, ∀ U : QMat 2, edgeLift i U = embedOp U w := by
  have hne := nextWire_ne hn i
  let w : Fin 2 ↪ Fin n := ⟨fun j => if j.val = 0 then i else nextWire i, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact hne h.symm
    · exact hne h⟩
  refine ⟨w, fun U => ?_⟩
  ext x y
  simp only [embedOp, Matrix.of_apply, edgeLift]
  have hc : (∀ a : Fin n, a ∉ Set.range w → x a = y a) ↔
      (∀ q, q ≠ i → q ≠ nextWire i → x q = y q) := by
    constructor
    · intro h q h1 h2
      refine h q ?_
      rintro ⟨j, hj⟩
      change (if j.val = 0 then i else nextWire i) = q at hj
      split_ifs at hj
      · exact h1 hj.symm
      · exact h2 hj.symm
    · intro h q hq
      exact h q (fun e => hq ⟨0, by rw [e]; rfl⟩) (fun e => hq ⟨1, by rw [e]; rfl⟩)
  have hx : ∀ x : Qubits n, x ∘ w = fun j : Fin 2 => if j.val = 0 then x i else x (nextWire i) := by
    intro x
    funext j
    change x (if j.val = 0 then i else nextWire i) = _
    split_ifs <;> rfl
  rw [hx, hx]
  exact (if_congr hc rfl rfl).symm

lemma edgeLift_mul (hn : 2 ≤ n) (i : Fin n) (A B : QMat 2) :
    edgeLift i (A * B) = edgeLift i A * edgeLift i B := by
  obtain ⟨w, h⟩ := edgeLift_eq hn i
  rw [h, h, h, embedOp_mul_eq]

lemma edgeLift_one (hn : 2 ≤ n) (i : Fin n) : edgeLift i (1 : QMat 2) = 1 := by
  obtain ⟨w, h⟩ := edgeLift_eq hn i
  rw [h, embedOp_one]

lemma edgeLift_mem (hn : 2 ≤ n) (i : Fin n) (C : Clifford.normalizer 2) :
    edgeLift i C.val.val ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨w, h⟩ := edgeLift_eq hn i
  rw [h]
  exact embedOp_unitary C.val.2 w

def Sg (G : Finset (Clifford.ProjectiveGroup 2)) (t : ℕ) (i : Fin n) (v : E n t) : ℝ :=
  ∑ g ∈ G, ‖v - R t (eg i g) v‖ ^ 2

lemma eg_unit (hn : 2 ≤ n) (i : Fin n) (g : Clifford.ProjectiveGroup 2) :
    eg i g ∈ unitaryGroup (Qubits n) ℂ :=
  edgeLift_mem hn i (Clifford.representative g)

lemma word_bound (hn : 2 ≤ n) (i : Fin n) (G : Finset (Clifford.ProjectiveGroup 2)) (v : E n t)
    (l : List (Clifford.ProjectiveGroup 2)) (hl : ∀ x ∈ l, x ∈ G) :
    ‖v - R t (edgeLift i (l.map Clifford.representative).prod.val.val) v‖
      ≤ l.length * Real.sqrt (Sg G t i v) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    change ‖v - R t (edgeLift i (1 : QMat 2)) v‖ ≤ _
    rw [edgeLift_one hn, R_one]
    simp
  | cons g l ih =>
    have ih' := ih fun x hx => hl x (by simp [hx])
    rw [List.map_cons, List.prod_cons]
    change ‖v - R t (edgeLift i ((Clifford.representative g).val.val *
      (l.map Clifford.representative).prod.val.val)) v‖ ≤ _
    rw [edgeLift_mul hn, R_mul_apply]
    set A := edgeLift i (Clifford.representative g).val.val with hA
    set w := R t (edgeLift i (l.map Clifford.representative).prod.val.val) v with hw
    have h1 : ‖v - R t A w‖ ≤ ‖v - R t A v‖ + ‖v - w‖ := by
      have e : v - R t A w = (v - R t A v) + R t A (v - w) := by rw [map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [R_norm (edgeLift_mem hn i (Clifford.representative g))]
    have h2 : ‖v - R t A v‖ ≤ Real.sqrt (Sg G t i v) := by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun g => ‖v - R t (eg i g) v‖ ^ 2)
        (fun _ _ => sq_nonneg _) (hl g (by simp))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

lemma word_length (G : Finset (Clifford.ProjectiveGroup 2)) (hG : IsCliffordGenSet G)
    [Fintype (Clifford.ProjectiveGroup 2)] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n t : ℕ), 2 ≤ n → ∀ (i : Fin n) (v : E n t) (g : Clifford.normalizer 2),
      ‖v - R t (edgeLift i g.val.val) v‖ ≤ L * Real.sqrt (Sg G t i v) := by
  choose l hl1 hl2 using hG.2.2
  refine ⟨1 + ∑ c, ((l c).length : ℝ), ?_, ?_⟩
  · have : (0 : ℝ) ≤ ∑ c, ((l c).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  intro n t hn i v g
  set c : Clifford.ProjectiveGroup 2 := Quotient.mk (Clifford.phaseSetoid 2) g with hc
  have h := hl2 c
  obtain ⟨z, hz, e⟩ := phase_of_mk_eq (U := g)
    (V := ((l c).map Clifford.representative).prod) (hc.symm.trans h)
  have eR : R t (edgeLift i g.val.val)
      = R t (edgeLift i ((l c).map Clifford.representative).prod.val.val) := by
    unfold R
    rw [e, edgeLift_smul, momentRep_smul z hz]
  rw [eR]
  refine (word_bound hn i G v (l c) (hl1 c)).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have := Finset.single_le_sum (f := fun c => ((l c).length : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  linarith

lemma perm_sum (m : ℕ) (f : Fin m → ℝ) :
    ((((List.finRange m).filter (fun j => j.val % 2 = 0)) ++
      ((List.finRange m).filter (fun j => j.val % 2 = 1))).map f).sum = ∑ j, f j := by
  have h : ((List.finRange m).filter (fun j => j.val % 2 = 1))
      = (List.finRange m).filter (fun j => !(decide (j.val % 2 = 0))) := by
    apply List.filter_congr
    intro j _
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h]
  rw [h, ((List.filter_append_perm _ _).map f).sum_eq, Fin.sum_univ_def]

lemma brick_bound (hn : 3 ≤ n) {L : ℝ} (G : Finset (Clifford.ProjectiveGroup 2))
    [Fintype (Clifford.ProjectiveGroup n)]
    (hL : ∀ (i : Fin n) (v : E n t) (g : Clifford.normalizer 2),
      ‖v - R t (edgeLift i g.val.val) v‖ ≤ L * Real.sqrt (Sg G t i v))
    (v : E n t) (hv : Φ (balancedUnitaryMoment (cliffordLaw n) t) v = 0) :
    ‖v‖ ^ 2 ≤ 200 * L ^ 2 * ∑ i : Fin n, Sg G t i v := by
  have hn2 : 2 ≤ n := by omega
  set σ := clRep n t with hσ
  have hu : IsURep σ := clRep_urep
  set B := ∫ g, σ g ∂ConstGapCircuits.brcc n with hB
  set Y := avg σ with hY
  let gate : Fin (n - 1) → Measure (ConstGapCircuits.Cl n) := fun j =>
    ConstGapCircuits.haarOn
      (ConstGapCircuits.localClifford (ConstGapCircuits.edgeSupport n j))
  let l : List (Fin (n - 1)) :=
    (List.finRange (n - 1)).filter (fun j => j.val % 2 = 0) ++
      (List.finRange (n - 1)).filter (fun j => j.val % 2 = 1)
  have hbr : ConstGapCircuits.brcc n = ConstGapCircuits.measureProduct (l.map gate) := by
    unfold ConstGapCircuits.brcc ConstGapCircuits.brickwork
    rw [List.map_append]
  have hprob : ∀ μ ∈ l.map gate, IsProbabilityMeasure μ := by
    intro μ hμ
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hμ
    exact ConstGapCircuits.haarOn_isProbability _
  let Q : Fin (n - 1) → (E n t →L[ℂ] E n t) := fun j => ∫ g, σ g ∂gate j
  have hBQ : B = (l.map Q).prod := by
    rw [hB, hbr, product_integral hu _ hprob, List.map_map]
    rfl
  have hQ : ∀ j, Q j = avg (σ.comp (ConstGapCircuits.localClifford
      (ConstGapCircuits.edgeSupport n j)).toSubgroup.subtype) := fun j => haarOn_integral hu _
  have hfin : IsFiniteMeasure (ConstGapCircuits.brcc n) := by
    rw [hbr]
    have : ∀ (L : List (Measure (ConstGapCircuits.Cl n))), (∀ μ ∈ L, IsProbabilityMeasure μ) →
        ∀ ν : Measure (ConstGapCircuits.Cl n), IsProbabilityMeasure ν →
        IsProbabilityMeasure (L.foldl Measure.mconv ν) := by
      intro L
      induction L with
      | nil => intro _ ν hν; exact hν
      | cons μ L ih =>
        intro h ν hν
        have := h μ (by simp)
        refine ih (fun ρ hρ => h ρ (by simp [hρ])) _ ?_
        unfold Measure.mconv
        exact Measure.isProbabilityMeasure_map continuous_mul.measurable.aemeasurable
    have := this _ hprob (Measure.dirac 1) inferInstance
    unfold ConstGapCircuits.measureProduct
    infer_instance
  have hgap : ‖B v - Y v‖ ≤ (1 - 1 / 80) * ‖v‖ := by
    have := gap_vec (clHom n t) continuous_clHom clHom_star (ConstGapCircuits.brcc n) (1 / 80)
      (by norm_num) (ConstGapCircuits.brickwork_clifford_gap n hn) v
    exact this
  have hY0 : Y v = 0 := by
    set x := Y v with hx
    have hinv : ∀ g, σ g x = x := fun g => avg_invariant hu g v
    have hfix : Φ (balancedUnitaryMoment (cliffordLaw n) t) x = x := by
      rw [Φ_fix_iff]
      refine clifford_fix _ fun C => ?_
      obtain ⟨h, c, hc, e⟩ := cl_lift C.2
      have := hinv h
      rw [hσ, clRep_apply, R_fix_iff, e, momentRep_smul c hc] at this
      exact this
    have h0 : ⟪x, x⟫_ℂ = 0 := by
      have h1 : ⟪x, x⟫_ℂ = ⟪x, v⟫_ℂ := avg_inner hu x v hinv
      rw [h1]
      conv_lhs => rw [← hfix]
      rw [(Φ_isProj clifford_proj.1 clifford_proj.2).symm, hv, inner_zero_right]
    exact inner_self_eq_zero.1 h0
  rw [hY0, sub_zero] at hgap
  have hQproj : ∀ P ∈ l.map Q, IsProj P := by
    intro P hP
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hP
    rw [hQ]
    exact avg_proj (hu.restrict _)
  have hub := union_bound (l.map Q) hQproj v
  rw [← hBQ, List.map_map, perm_sum (n - 1) ((fun P => ‖v - P v‖ ^ 2) ∘ Q)] at hub
  have hterm : ∀ j : Fin (n - 1),
      ‖v - Q j v‖ ^ 2 ≤ L ^ 2 * Sg G t (⟨j.val, by omega⟩ : Fin n) v := by
    intro j
    have h1 : ‖v - Q j v‖ ≤ L * Real.sqrt (Sg G t (⟨j.val, by omega⟩ : Fin n) v) := by
      rw [hQ]
      refine avg_dist (hu.restrict _) v _ fun h => ?_
      obtain ⟨g, hg⟩ := cl_local hn2 j h.val h.2
      change ‖v - R t (qm (h.val.val : ConstGapCircuits.Mat n)) v‖ ≤ _
      rw [hg]
      exact hL _ v g
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 0 ≤ Sg G t (⟨j.val, by omega⟩ : Fin n) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [mul_pow, Real.sq_sqrt h3] at h2
  have hsum : ∑ j : Fin (n - 1), ‖v - Q j v‖ ^ 2 ≤ L ^ 2 * ∑ i : Fin n, Sg G t i v := by
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let ι : Fin (n - 1) ↪ Fin n := Fin.castLEEmb (by omega)
    have : ∑ j : Fin (n - 1), Sg G t (ι j) v = ∑ i ∈ Finset.univ.map ι, Sg G t i v := by
      rw [Finset.sum_map]
    refine this.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBv : ‖B v‖ ^ 2 ≤ (79 / 80) ^ 2 * ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hgap 2
    rw [mul_pow] at this
    norm_num at this ⊢
    exact this
  have hsum' : ∑ j : Fin (n - 1), ((fun P : E n t →L[ℂ] E n t => ‖v - P v‖ ^ 2) ∘ Q) j
      ≤ L ^ 2 * ∑ i : Fin n, Sg G t i v := hsum
  nlinarith [sq_nonneg ‖v‖]

lemma chi_gap (G : Finset (Clifford.ProjectiveGroup 2)) (hG : IsCliffordGenSet G) {L : ℝ}
    (hL1 : 1 ≤ L) (hn : 3 ≤ n) [Fintype (Clifford.ProjectiveGroup n)]
    (hL : ∀ (i : Fin n) (v : E n t) (g : Clifford.normalizer 2),
      ‖v - R t (edgeLift i g.val.val) v‖ ≤ L * Real.sqrt (Sg G t i v)) :
    specNorm (balancedUnitaryMoment (chiLaw G n) t - balancedUnitaryMoment (cliffordLaw n) t)
      ≤ 1 - (1 / (400 * G.card * L ^ 2)) / n := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hne : G.Nonempty := ⟨_, hG.1⟩
  set γ : ℝ := 1 / (400 * G.card * L ^ 2) with hγ
  set Mχ := balancedUnitaryMoment (chiLaw (n := n) G) t with hMχ
  set MC := balancedUnitaryMoment (cliffordLaw n) t with hMC
  have hCp : IsProj (Φ MC) := Φ_isProj clifford_proj.1 clifford_proj.2
  have hχh : Mχ.IsHermitian := chi_herm hn0 hG
  have hcard : (1 : ℝ) ≤ G.card := by exact_mod_cast hne.card_pos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγG : γ ≤ 1 / G.card := by
    rw [hγ]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    nlinarith
  have hγ1 : γ ≤ 1 := hγG.trans (by
    rw [div_le_one (by positivity)]; exact hcard)
  have hγn : γ / n ≤ γ := div_le_self hγ0.le (by linarith)
  have hγn1 : γ / n < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  -- the quadratic form of `Mχ`
  have hform : ∀ v : E n t, (⟪v, Φ Mχ v⟫_ℂ).re
      = (n : ℝ)⁻¹ * ∑ i : Fin n, (G.card : ℝ)⁻¹ * ∑ g ∈ G, (⟪v, R t (eg i g) v⟫_ℂ).re := by
    intro v
    have e : Φ Mχ = (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin n,
        ((((G.card : ℝ)⁻¹ : ℝ)) : ℂ) • ∑ g ∈ G, R t (eg i g) := by
      rw [hMχ, chi_moment G hne hn0]
      simp only [map_smul, map_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl
    rw [e]
    simp only [_root_.smul_apply, _root_.sum_apply, inner_smul_right, inner_sum,
      Complex.re_ofReal_mul, Complex.re_sum]
  have hre : ∀ (v : E n t) (i : Fin n) (g : Clifford.ProjectiveGroup 2),
      (⟪v, R t (eg i g) v⟫_ℂ).re = ‖v‖ ^ 2 - ‖v - R t (eg i g) v‖ ^ 2 / 2 := by
    intro v i g
    have := norm_sub_sq (𝕜 := ℂ) v (R t (eg i g) v)
    rw [R_norm (eg_unit hn2 i g)] at this
    change _ = _ - 2 * (⟪v, R t (eg i g) v⟫_ℂ).re + _ at this
    linarith
  have hform2 : ∀ v : E n t, (⟪v, Φ Mχ v⟫_ℂ).re
      = ‖v‖ ^ 2 - (∑ i : Fin n, Sg G t i v) / (2 * n * G.card) := by
    intro v
    rw [hform]
    have h1 : ∀ i : Fin n, (G.card : ℝ)⁻¹ * ∑ g ∈ G, (⟪v, R t (eg i g) v⟫_ℂ).re
        = ‖v‖ ^ 2 - (2 * G.card : ℝ)⁻¹ * Sg G t i v := by
      intro i
      simp only [hre]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      unfold Sg
      field_simp
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlow : ∀ v : E n t, -((1 - 2 / G.card) * ‖v‖ ^ 2) ≤ (⟪v, Φ Mχ v⟫_ℂ).re := by
    intro v
    have h1 : ∀ i : Fin n, (2 - (G.card : ℝ)) * ‖v‖ ^ 2
        ≤ ∑ g ∈ G, (⟪v, R t (eg i g) v⟫_ℂ).re := by
      intro i
      set e : Clifford.ProjectiveGroup 2 := Quotient.mk (Clifford.phaseSetoid 2) 1 with he
      have heG : e ∈ G := hG.1
      have h2 : R t (eg i e) = (1 : E n t →L[ℂ] E n t) := by
        have h3 : momentRep t (eg i e) = (1 : Matrix (Idx n t) (Idx n t) ℂ) := by
          obtain ⟨z, hz, ez⟩ := phase_of_mk_eq (mk_representative e)
          unfold eg
          rw [ez, edgeLift_smul, momentRep_smul z hz]
          change momentRep t (edgeLift i (1 : QMat 2)) = 1
          rw [edgeLift_one hn2, momentRep_one]
        unfold R
        rw [h3, map_one]
      have h4 : (⟪v, R t (eg i e) v⟫_ℂ).re = ‖v‖ ^ 2 := by
        rw [h2]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) v
      have h5 : ∀ g ∈ G.erase e, -‖v‖ ^ 2 ≤ (⟪v, R t (eg i g) v⟫_ℂ).re := by
        intro g _
        have h6 : |(⟪v, R t (eg i g) v⟫_ℂ).re| ≤ ‖v‖ * ‖R t (eg i g) v‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        rw [R_norm (eg_unit hn2 i g), ← sq] at h6
        exact (abs_le.1 h6).1
      have h7 := Finset.sum_le_sum h5
      rw [Finset.sum_const, Finset.card_erase_of_mem heG, nsmul_eq_mul,
        Nat.cast_sub hne.card_pos, Nat.cast_one] at h7
      rw [← Finset.add_sum_erase G _ heG, h4]
      linarith
    rw [hform]
    have h8 : ∀ i : Fin n, -((1 - 2 / (G.card : ℝ)) * ‖v‖ ^ 2)
        ≤ (G.card : ℝ)⁻¹ * ∑ g ∈ G, (⟪v, R t (eg i g) v⟫_ℂ).re := by
      intro i
      have := mul_le_mul_of_nonneg_left (h1 i) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) G.card))
      refine le_trans (le_of_eq ?_) this
      have : (G.card : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h9 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h8 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h9
    have := mul_le_mul_of_nonneg_left h9 (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
    have hn1 : (n : ℝ) ≠ 0 := by positivity
    rwa [inv_mul_cancel_left₀ hn1] at this
  -- orthogonal complement of the invariants
  have hperp : ∀ w : E n t, Φ MC w = 0 → |(⟪w, Φ Mχ w⟫_ℂ).re| ≤ (1 - γ / n) * ‖w‖ ^ 2 := by
    intro w hw
    have hb := brick_bound hn G hL w hw
    rw [abs_le]
    constructor
    · refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (hlow w)
      have : γ / n ≤ 2 / G.card := hγn.trans (hγG.trans (by gcongr; norm_num))
      linarith
    · rw [hform2]
      have key : γ / n * ‖w‖ ^ 2 ≤ (∑ i : Fin n, Sg G t i w) / (2 * n * G.card) := by
        have hL0 : L ≠ 0 := by positivity
        have hG0 : (G.card : ℝ) ≠ 0 := by positivity
        have hn1 : (n : ℝ) ≠ 0 := by positivity
        have e : γ / n * (200 * L ^ 2 * ∑ i : Fin n, Sg G t i w)
            = (∑ i : Fin n, Sg G t i w) / (2 * n * G.card) := by
          rw [hγ]; field_simp; ring
        rw [← e]
        exact mul_le_mul_of_nonneg_left hb (div_nonneg hγ0.le (Nat.cast_nonneg _))
      linarith
  have hEsym : ∀ u v : E n t, ⟪Φ (Mχ - MC) u, v⟫_ℂ = ⟪u, Φ (Mχ - MC) v⟫_ℂ := by
    intro u v
    rw [Φ_inner, (hχh.sub clifford_proj.1).eq]
  have hEC : Mχ * MC = MC := chi_mul_clifford hn2 hne
  have hEform : ∀ v : E n t, |(⟪v, Φ (Mχ - MC) v⟫_ℂ).re| ≤ (1 - γ / n) * ‖v‖ ^ 2 := by
    intro v
    set w := v - Φ MC v with hw
    have hw0 : Φ MC w = 0 := by rw [hw, map_sub, hCp.idem, sub_self]
    have hEw : Φ (Mχ - MC) w = Φ (Mχ - MC) v := by
      have : Φ (Mχ - MC) (Φ MC v) = 0 := by
        change (Φ (Mχ - MC) * Φ MC) v = 0
        rw [← map_mul, Matrix.sub_mul, hEC, clifford_proj.2, sub_self, map_zero]
        rfl
      rw [hw, map_sub, this, sub_zero]
    have h3 : Φ (Mχ - MC) w = Φ Mχ w := by
      rw [map_sub Φ Mχ MC, _root_.sub_apply, hw0, sub_zero]
    have h1 : ⟪v, Φ (Mχ - MC) v⟫_ℂ = ⟪w, Φ Mχ w⟫_ℂ := by
      calc ⟪v, Φ (Mχ - MC) v⟫_ℂ = ⟪v, Φ (Mχ - MC) w⟫_ℂ := by rw [hEw]
        _ = ⟪Φ (Mχ - MC) v, w⟫_ℂ := (hEsym _ _).symm
        _ = ⟪Φ (Mχ - MC) w, w⟫_ℂ := by rw [hEw]
        _ = ⟪w, Φ (Mχ - MC) w⟫_ℂ := hEsym _ _
        _ = ⟪w, Φ Mχ w⟫_ℂ := by rw [h3]
    rw [h1]
    refine (hperp w hw0).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by have := hCp.pyth v
          rw [← hw] at this
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
            (by nlinarith [sq_nonneg ‖Φ MC v‖])) 2
  have hbound := norm_le_of_form (Φ (Mχ - MC)) hEsym (1 - γ / n) (by linarith) hEform
  have hop : ‖(Φ (Mχ - MC) : E n t →L[ℂ] E n t)‖ ≤ 1 - γ / n :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) hbound
  unfold specNorm
  exact hop

/-! ### The insertion gap, Eq. (14) -/

lemma rpr_bound (hn : 2 ≤ n) (w : E n t)
    (hw : Φ (balancedUnitaryMoment (haarLaw n) t) w = 0)
    (b : ℝ) (Q : ConstGapCircuits.PauliIndex n → (E n t →L[ℂ] E n t))
    (hQ : ∀ p, Q p = ∫ g, suRep n t g ∂ConstGapCircuits.haarOn
      (ConstGapCircuits.thetaSubgroup (MonoidHom.id _) ConstGapCircuits.circleAngles p.val))
    (hQp : ∀ p, IsProj (Q p)) (hb : ∀ p, ‖w - Q p w‖ ^ 2 ≤ b) :
    ‖w‖ ^ 2 ≤ 16 * b := by
  have hu : IsURep (suRep n t) := suRep_urep
  set B := ∫ g, suRep n t g ∂ConstGapCircuits.rpr n with hB
  set Y := avg (suRep n t) with hY
  have hcard : 0 < Fintype.card (ConstGapCircuits.PauliIndex n) := by
    refine Fintype.card_pos_iff.2 ⟨⟨fun _ => 1, fun h => ?_⟩⟩
    have := congrFun h ⟨0, by omega⟩
    exact one_ne_zero this
  set N := Fintype.card (ConstGapCircuits.PauliIndex n) with hN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard.ne'
  have hfin : IsFiniteMeasure (ConstGapCircuits.rpr n) := by
    constructor
    unfold ConstGapCircuits.rpr
    rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hN0))
      (ENNReal.sum_lt_top.2 fun _ _ => measure_lt_top _ _)
  have hBQ : B = ((N : ℂ))⁻¹ • ∑ p, Q p := by
    rw [hB]
    unfold ConstGapCircuits.rpr
    rw [integral_smul_measure, integral_finsetSum_measure fun p _ => hu.integrable _]
    simp only [hQ]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hN, ← Complex.coe_smul]
    push_cast
    rfl
  have hgap : ‖B w - Y w‖ ≤ (1 - 1 / 16) * ‖w‖ := by
    have h16 : (1 / 16 : ℝ) ≤ ConstGapCircuits.spectralGap (ConstGapCircuits.rpr n) := by
      have := ConstGapCircuits.main_spectral_gaps.1 n (by omega)
      norm_num at this ⊢
      exact this.le
    exact gap_vec (suHom n t) continuous_suHom suHom_star (ConstGapCircuits.rpr n) (1 / 16)
      (by norm_num) h16 w
  have hY0 : Y w = 0 := by
    set x := Y w with hx
    have hinv : ∀ g, suRep n t g x = x := fun g => avg_invariant hu g w
    have hfix : Φ (balancedUnitaryMoment (haarLaw n) t) x = x := by
      rw [Φ_fix_iff]
      refine haar_fix _ fun U hU => ?_
      obtain ⟨s, c, hc, e⟩ := su_lift hU
      have := hinv s
      rw [suRep_apply, R_fix_iff, e, momentRep_smul c hc] at this
      exact this
    have h0 : ⟪x, x⟫_ℂ = 0 := by
      have h1 : ⟪x, x⟫_ℂ = ⟪x, w⟫_ℂ := avg_inner hu x w hinv
      rw [h1]
      conv_lhs => rw [← hfix]
      rw [(Φ_isProj haar_proj.1 haar_proj.2).symm, hw, inner_zero_right]
    exact inner_self_eq_zero.1 h0
  rw [hY0, sub_zero] at hgap
  have hform : (⟪w, B w⟫_ℂ).re ≤ (1 - 1 / 16) * ‖w‖ ^ 2 := by
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hgap (norm_nonneg w)
    exact this.trans (le_of_eq (by ring))
  have hform2 : (⟪w, B w⟫_ℂ).re = (N : ℝ)⁻¹ * ∑ p, ‖Q p w‖ ^ 2 := by
    rw [hBQ]
    have : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    simp only [_root_.smul_apply, _root_.sum_apply, inner_smul_right, inner_sum,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => (hQp p).re_inner w
  have hlow : ‖w‖ ^ 2 - b ≤ (N : ℝ)⁻¹ * ∑ p, ‖Q p w‖ ^ 2 := by
    have h1 : ∀ p, ‖w‖ ^ 2 - b ≤ ‖Q p w‖ ^ 2 := by
      intro p
      have h2 := (hQp p).pyth w
      have h3 := hb p
      linarith
    have h4 := Finset.sum_le_sum (s := Finset.univ) fun p _ => h1 p
    rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul] at h4
    have := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N))
    have hN1 : (N : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
    rwa [inv_mul_cancel_left₀ hN1] at this
  linarith

lemma rot_Z (hn : 0 < n) (θ : ℝ) :
    rot n θ = (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • W (Z0 (⟨0, hn⟩ : Fin n)) := by
  rw [rot_eq hn, W_Z0, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
  congr 1
  funext y
  rw [Complex.exp_mul_I]
  simp only [Pi.smul_apply, smul_eq_mul]
  cases y ⟨0, hn⟩
  · simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  · simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring

lemma insertion_bound (hn : 2 ≤ n) [Fintype (Clifford.ProjectiveGroup n)] (w : E n t)
    (hwC : ∀ C : Clifford.normalizer n, R t C.val.val w = w)
    (hw : Φ (balancedUnitaryMoment (haarLaw n) t) w = 0) :
    ‖w‖ ^ 2 ≤ 16 * ‖w - Φ (balancedUnitaryMoment (xiLaw n) t) w‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  have hu : IsURep (suRep n t) := suRep_urep
  set u := Φ (balancedUnitaryMoment (xiLaw n) t) w with hu'
  have huinv : ∀ θ : ℝ, R t (rot n θ) u = u := by
    intro θ
    rw [hu']
    change (Φ (momentRep t (rot n θ)) * Φ (balancedUnitaryMoment (xiLaw n) t)) w = _
    rw [← map_mul, momentRep_rot_mul_xi hn0]
  let H : ConstGapCircuits.PauliIndex n → ClosedSubgroup (ConstGapCircuits.SU n) := fun p =>
    ConstGapCircuits.thetaSubgroup (MonoidHom.id _) ConstGapCircuits.circleAngles p.val
  refine rpr_bound hn w hw _ (fun p => ∫ g, suRep n t g ∂ConstGapCircuits.haarOn (H p))
    (fun _ => rfl) (fun p => ?_) (fun p => ?_)
  · rw [haarOn_integral hu]
    exact avg_proj (hu.restrict _)
  rw [haarOn_integral hu]
  -- the conjugating Clifford
  let bits : Fin 4 → ZMod 2 × ZMod 2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]
  have hbits : ∀ k : Fin 4, letter (bits k).1 (bits k).2 = lf k := by
    intro k
    fin_cases k <;> rfl
  have hbits0 : ∀ k : Fin 4, bits k = 0 → k = 0 := by decide
  set x : Lab n := (fun i => (bits (p.val i)).1, fun i => (bits (p.val i)).2) with hxdef
  have hx : (pauliOps fun i => lf (p.val i)) = W x := by
    unfold W
    congr 1
    funext i
    exact (hbits _).symm
  have hx0 : x ≠ 0 := by
    intro h0
    apply p.2
    funext i
    refine hbits0 _ (Prod.ext ?_ ?_)
    · exact congrFun (congrArg Prod.fst h0) i
    · exact congrFun (congrArg Prod.snd h0) i
  obtain ⟨V, hV, eV⟩ := trans_Z0 (⟨0, hn0⟩ : Fin n) x hx0
  have hVu : (V : QMat n) ∈ unitaryGroup (Qubits n) ℂ := V.2
  have hV1 : (V : QMat n)ᴴ * (V : QMat n) = 1 := mem_unitaryGroup_iff'.1 V.2
  have hV2 : (V : QMat n) * (V : QMat n)ᴴ = 1 := mem_unitaryGroup_iff.1 V.2
  set y := R t (V : QMat n) u with hy
  have hwV : R t (V : QMat n) w = w := hwC ⟨V, hV⟩
  have hdist : ‖w - y‖ = ‖w - u‖ := by
    conv_lhs => rw [← hwV]
    rw [hy, ← map_sub, R_norm hVu]
  have hgen : ∀ (U : ConstGapCircuits.SU n) (θ : ℝ),
      (U : ConstGapCircuits.Mat n) = ConstGapCircuits.rotation p.val θ → suRep n t U y = y := by
    intro U θ hU
    have hq : qm (U : ConstGapCircuits.Mat n) = (V : QMat n) * rot n θ * (V : QMat n)ᴴ := by
      rw [hU, rot_Z hn0]
      have e1 : qm (ConstGapCircuits.rotation p.val θ)
          = (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • W x := by
        have : qm (ConstGapCircuits.rotation p.val θ)
            = (Real.cos θ : ℂ) • qm 1 + (Complex.I * (Real.sin θ : ℂ))
              • qm (ConstGapCircuits.pauli p.val) := rfl
        rw [this, qm_one, qm_pauli, hx]
      rw [e1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hV2, eV]
    rw [suRep_apply, hq, hy, ← R_mul_apply, Matrix.mul_assoc, hV1, Matrix.mul_one,
      R_mul_apply, huinv]
  have hinv : ∀ g : H p, suRep n t g.val y = y := by
    intro g
    let S : Subgroup (ConstGapCircuits.SU n) :=
      { carrier := {U | suRep n t U y = y}
        one_mem' := by
          change suRep n t 1 y = y
          rw [map_one]; rfl
        mul_mem' := fun {a b} ha hb => by
          change suRep n t (a * b) y = y
          rw [← rep_mul, hb, ha]
        inv_mem' := fun {a} ha => by
          change suRep n t a⁻¹ y = y
          conv_lhs => rw [← ha]
          exact rep_inv_apply a y }
    have hS : IsClosed (S : Set (ConstGapCircuits.SU n)) :=
      isClosed_eq (hu.cont.clm_apply continuous_const) continuous_const
    have hle : (H p).toSubgroup ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le S).2 ?_) hS
      rintro U (⟨θ, _, hU⟩ | ⟨hd, _⟩)
      · exact hgen U θ hU
      · exfalso
        have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        have : DiscreteTopology ConstGapCircuits.circleAngles := hd
        have hc : CompactSpace ConstGapCircuits.circleAngles :=
          isCompact_iff_compactSpace.mp ConstGapCircuits.circleAngles.isClosed'.isCompact
        have hfin : Finite ConstGapCircuits.circleAngles := finite_of_compact_of_discrete
        have : Finite ConstGapCircuits.AngleGroup :=
          Finite.of_injective (fun a => (⟨a, trivial⟩ : ConstGapCircuits.circleAngles))
            fun a b h => congrArg Subtype.val h
        have : Infinite (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) :=
          (Set.Ico_infinite (by linarith [Real.two_pi_pos])).to_subtype
        have : Infinite ConstGapCircuits.AngleGroup :=
          Infinite.of_injective
            (fun a : Set.Ico (0 : ℝ) (0 + 2 * Real.pi) =>
              ((AddCircle.equivIco (2 * Real.pi) 0).symm a : ConstGapCircuits.AngleGroup))
            (AddCircle.equivIco (2 * Real.pi) 0).symm.injective
        exact not_finite ConstGapCircuits.AngleGroup
    exact hle g.2
  have hproj := avg_proj (hu.restrict (H p))
  have hfix : avg ((suRep n t).comp (H p).toSubgroup.subtype) y = y :=
    avg_fixed (hu.restrict (H p)) y hinv
  have := hproj.dist_le w y hfix
  rw [hdist] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma xi_psd (hn : 2 ≤ n) [Fintype (Clifford.ProjectiveGroup n)] :
    (balancedUnitaryMoment (cliffordLaw n) t * (1 - balancedUnitaryMoment (xiLaw n) t) *
        balancedUnitaryMoment (cliffordLaw n) t -
      (1 / 16 : ℝ) • (balancedUnitaryMoment (cliffordLaw n) t
        - balancedUnitaryMoment (haarLaw n) t)).PosSemidef := by
  have hn0 : 0 < n := by omega
  set MC := balancedUnitaryMoment (cliffordLaw n) t with hMC
  set MH := balancedUnitaryMoment (haarLaw n) t with hMH
  set MX := balancedUnitaryMoment (xiLaw n) t with hMX
  have hC : MC.IsHermitian := clifford_proj.1
  have hH : MH.IsHermitian := haar_proj.1
  have hCH : MC * MH = MH := moment_mul_haar good_clifford
  have hHC : MH * MC = MH := by
    have := congrArg conjTranspose hCH
    rwa [conjTranspose_mul, hC.eq, hH.eq] at this
  have hXH : MX * MH = MH := moment_mul_haar (good_xi hn0)
  have hCp : IsProj (Φ MC) := Φ_isProj hC clifford_proj.2
  have hHp : IsProj (Φ MH) := Φ_isProj hH haar_proj.2
  have hXp : IsProj (Φ MX) := Φ_isProj (xi_proj hn0).1 (xi_proj hn0).2
  rw [← Complex.coe_smul]
  set A := MC * (1 - MX) * MC - (((1 / 16 : ℝ)) : ℂ) • (MC - MH) with hA
  have hAh : A.IsHermitian := by
    refine IsHermitian.sub ?_ ?_
    · have := isHermitian_conjTranspose_mul_mul MC (isHermitian_one.sub (xi_proj (t := t) hn0).1)
      rwa [hC.eq] at this
    · unfold IsHermitian
      rw [conjTranspose_smul, (hC.sub hH).eq, RCLike.star_def, Complex.conj_ofReal]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hAh fun z => ?_
  set x : E n t := WithLp.toLp 2 z with hx
  have hre : (star z ⬝ᵥ (A *ᵥ z)) = ⟪x, Φ A x⟫_ℂ := by
    rw [Φ_apply, hx, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have him : (star z ⬝ᵥ (A *ᵥ z)).im = 0 := hAh.im_star_dotProduct_mulVec_self z
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rw [hre]
  set v := Φ MC x with hv
  set w := v - Φ MH v with hw
  have hCv : Φ MC v = v := hCp.idem x
  have hCH' : ∀ y : E n t, Φ MC (Φ MH y) = Φ MH y := fun y => by
    change (Φ MC * Φ MH) y = _
    rw [← map_mul, hCH]
  have hXH' : ∀ y : E n t, Φ MX (Φ MH y) = Φ MH y := fun y => by
    change (Φ MX * Φ MH) y = _
    rw [← map_mul, hXH]
  have hHx : Φ MH x = Φ MH v := by
    rw [hv]
    change _ = (Φ MH * Φ MC) x
    rw [← map_mul, hHC]
  have hCw : Φ MC w = w := by rw [hw, map_sub, hCv, hCH']
  have hHw : Φ MH w = 0 := by rw [hw, map_sub, hHp.idem, sub_self]
  have hwC : ∀ C : Clifford.normalizer n, R t C.val.val w = w := by
    intro C
    rw [R_fix_iff]
    exact (clifford_fixed_iff _).1 ((Φ_fix_iff _ _).1 hCw) C
  have hbound := insertion_bound hn w hwC hHw
  rw [← hMX] at hbound
  have hXw : w - Φ MX w = v - Φ MX v := by
    rw [hw, map_sub, hXH']; abel
  rw [hXw] at hbound
  have e1 : (⟪x, Φ (MC * (1 - MX) * MC) x⟫_ℂ).re = ‖v - Φ MX v‖ ^ 2 := by
    have : Φ (MC * (1 - MX) * MC) x = Φ MC (v - Φ MX v) := by
      rw [map_mul, map_mul, map_sub, map_one]
      rfl
    rw [this, ← hCp.symm, ← hv]
    have h1 := hXp.pyth v
    rw [inner_sub_right, Complex.sub_re, hXp.re_inner]
    have h2 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [h2]
    linarith
  have e2 : (⟪x, Φ (MC - MH) x⟫_ℂ).re = ‖w‖ ^ 2 := by
    rw [map_sub, _root_.sub_apply, inner_sub_right, Complex.sub_re, hCp.re_inner, hHp.re_inner,
      ← hv, hHx]
    have h1 := hHp.pyth v
    rw [← hw] at h1
    linarith
  rw [hA, map_sub, _root_.sub_apply, inner_sub_right, Complex.sub_re, map_smul,
    _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul, e1, e2]
  linarith

end QuantumHMMR.Dev.L42

namespace QuantumHMMR

open QuantumHMMR.Dev.L42 QuantumHMMR.Dev.Mom

theorem chk_lemma_4_2 [∀ n, Fintype (Clifford.ProjectiveGroup n)]
    (G : Finset (Clifford.ProjectiveGroup 2)) (hG : IsCliffordGenSet G) :
    (∀ t ≥ 4, ∀ n : ℕ,
      (balancedUnitaryMoment (cliffordLaw n) t).IsHermitian ∧
      balancedUnitaryMoment (cliffordLaw n) t * balancedUnitaryMoment (cliffordLaw n) t =
        balancedUnitaryMoment (cliffordLaw n) t ∧
      (∀ v, balancedUnitaryMoment (cliffordLaw n) t *ᵥ v = v ↔
        ∀ C : Clifford.normalizer n, momentRep t C.val.val *ᵥ v = v) ∧
      (balancedUnitaryMoment (haarLaw n) t).IsHermitian ∧
      balancedUnitaryMoment (haarLaw n) t * balancedUnitaryMoment (haarLaw n) t =
        balancedUnitaryMoment (haarLaw n) t ∧
      (∀ v, balancedUnitaryMoment (haarLaw n) t *ᵥ v = v ↔
        ∀ U ∈ Matrix.unitaryGroup (Qubits n) ℂ, momentRep t U *ᵥ v = v) ∧
      (∀ v, balancedUnitaryMoment (haarLaw n) t *ᵥ v = v →
        balancedUnitaryMoment (cliffordLaw n) t *ᵥ v = v)) ∧
    (∀ t ≥ 4, ∃ n₀ : ℕ, ∀ n ≥ n₀, (balancedUnitaryMoment (cliffordLaw n) t).rank = Dt t) ∧
    ∃ γ a : ℝ, ∀ t ≥ 4, IsGapPair G t γ a := by
  refine ⟨fun t _ n => ?_, fun t ht => ⟨t, fun n hn => ?_⟩, ?_⟩
  · refine ⟨clifford_proj.1, clifford_proj.2, clifford_fixed_iff, haar_proj.1, haar_proj.2,
      haar_fixed_iff, fun v hv => ?_⟩
    exact (clifford_fixed_iff v).2 fun C => (haar_fixed_iff v).1 hv _ C.val.2
  · exact clifford_rank t (by omega) (by omega)
  · obtain ⟨L, hL1, hL⟩ := word_length G hG
    have hne : G.Nonempty := ⟨_, hG.1⟩
    have hcard : (1 : ℝ) ≤ G.card := by exact_mod_cast hne.card_pos
    refine ⟨1 / (400 * G.card * L ^ 2), 1 / 16, fun t _ => ⟨by positivity, by norm_num, 3,
      fun n hn => ⟨?_, ?_⟩⟩⟩
    · exact chi_gap G hG hL1 hn (hL n t (by omega))
    · exact xi_psd (by omega)

end QuantumHMMR
end
end

theorem solution : type_of% @QuantumHMMR.chk_lemma_4_2 := @QuantumHMMR.chk_lemma_4_2
