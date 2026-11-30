-- Prove2me | solution 1 for MixedCloning.Optimal.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:50.513771+00:00
-- url     : https://prove2.me/submissions/4e55cd01-3419-4c55-906f-9ead78fa1fbe

import Theorems.hex_d7.hex_cf.Thm_MixedCloning_Optimal_q_hom
import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank
import Theorems.hex_30.hex_fe.Thm_MixedCloning_Optimal_haar_mul_right
import Theorems.hex_67.hex_f1.Thm_MixedCloning_Optimal_q_isometry_natural
import Theorems.hex_dc.hex_60.Thm_MixedCloning_Optimal_q_twirl
import Theorems.hex_7c.hex_07.Thm_MixedCloning_Optimal_branch_family_props

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal.L22
attribute [local instance] Classical.propDecidable Classical.decEq

section Integrals
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma integral_linmap {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (L : Matrix a b ℂ →ₗ[ℂ] Matrix c e ℂ) (f : X → Matrix a b ℂ) (hf : Continuous f) :
    ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ) := by
  have hi : Integrable (fun x => (Matrix.of.symm (f x) : a → b → ℂ)) μ :=
    (show Continuous (fun x => (Matrix.of.symm (f x) : a → b → ℂ)) from hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L' : (a → b → ℂ) →ₗ[ℂ] (c → e → ℂ) := L
  exact (LinearMap.toContinuousLinearMap L').integral_comp_comm hi

lemma integral_add' {a b : Type} [Fintype a] [Fintype b]
    (f g : X → Matrix a b ℂ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  have hi : Integrable (fun x => (Matrix.of.symm (f x) : a → b → ℂ)) μ :=
    (show Continuous (fun x => (Matrix.of.symm (f x) : a → b → ℂ)) from hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => (Matrix.of.symm (g x) : a → b → ℂ)) μ :=
    (show Continuous (fun x => (Matrix.of.symm (g x) : a → b → ℂ)) from hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_add hi hj

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
lemma integral_const' [IsProbabilityMeasure μ] {a b : Type} [Fintype a] [Fintype b] (C : Matrix a b ℂ) :
    ∫ _x, C ∂μ = C := by
  simp

end Integrals

lemma continuous_kron {Y a b c e : Type} [TopologicalSpace Y] {A : Y → Matrix a b ℂ}
    {B : Y → Matrix c e ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun y => Matrix.kronecker (A y) (B y) :=
  continuous_matrix fun i j => by
    show Continuous fun y => A y i.1 j.1 * B y i.2 j.2
    exact (hA.matrix_elem i.1 j.1).mul (hB.matrix_elem i.2 j.2)

/-! ### embedMatrix -/

lemma fin_ne (d : ℕ) (x : Fin d) : (x : ℕ) ≠ d := x.isLt.ne
lemma fin_ne' (d : ℕ) (x : Fin d) : d ≠ (x : ℕ) := x.isLt.ne'

lemma embedMatrix_mul (d : ℕ) (A B : Op (Fin d)) :
    embedMatrix d A * embedMatrix d B = embedMatrix d (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [embedMatrix, Matrix.mul_apply, fin_ne]

lemma embedMatrix_one (d : ℕ) : embedMatrix d (1 : Op (Fin d)) = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [embedMatrix, Matrix.one_apply, Fin.ext_iff, fin_ne, fin_ne']

lemma embedMatrix_conjTranspose (d : ℕ) (A : Op (Fin d)) :
    embedMatrix d Aᴴ = (embedMatrix d A)ᴴ := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [embedMatrix, Matrix.conjTranspose_apply, fin_ne]

lemma embedMatrix_mem (d : ℕ) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    embedMatrix d (V : Op (Fin d)) ∈ Matrix.unitaryGroup (Fin (d+1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := (Matrix.mem_unitaryGroup_iff'.mp V.2)
  rw [Matrix.star_eq_conjTranspose] at h ⊢
  rw [← embedMatrix_conjTranspose, embedMatrix_mul, h, embedMatrix_one]

/-! ### projectors -/

lemma baseProjector_succ (d r : ℕ) (hr : 1 ≤ r) :
    baseProjector (d+1) r = embedMatrix d (baseProjector d (r-1)) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [embedMatrix, baseProjector, Matrix.diagonal_apply, Fin.ext_iff, fin_ne, fin_ne']
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

lemma baseProjector_herm (d r : ℕ) : (baseProjector d r)ᴴ = baseProjector d r := by
  simp [baseProjector, Matrix.diagonal_conjTranspose]

lemma baseProjector_idem (d r : ℕ) : baseProjector d r * baseProjector d r = baseProjector d r := by
  simp [baseProjector, Matrix.diagonal_mul_diagonal]

/-- Isometry onto the last `r` coordinates. -/
def lastIso (n r : ℕ) : Matrix (Fin n) (Fin r) ℂ := fun i k => if i.val = n - r + k.val then 1 else 0

lemma lastIso_isometry (n r : ℕ) (h : r ≤ n) : (lastIso n r)ᴴ * lastIso n r = 1 := by
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨n - r + k.val, by omega⟩ : Fin n)]
  · simp [lastIso, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff]
  · intro i _ hi
    have : i.val ≠ n - r + k.val := fun e => hi (Fin.ext e)
    simp [lastIso, Matrix.conjTranspose_apply, this]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma lastIso_proj (n r : ℕ) (h : r ≤ n) : lastIso n r * (lastIso n r)ᴴ = baseProjector n r := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : n - r ≤ i.val
  · rw [Finset.sum_eq_single (⟨i.val - (n - r), by omega⟩ : Fin r)]
    · simp only [lastIso, Matrix.conjTranspose_apply, baseProjector, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have : j.val ≠ n - r + (i.val - (n - r)) := fun e => hij (Fin.ext (by omega))
        simp [hij, this]
    · intro k _ hk
      have : i.val ≠ n - r + k.val := fun e => hk (Fin.ext (by simp; omega))
      simp [lastIso, this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp only [baseProjector, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    · intro k _
      have : i.val ≠ n - r + k.val := by omega
      simp [lastIso, this]

/-! ### the compression `Ŵ = J W Jᴴ + (1 - J Jᴴ)` -/

section Hat
variable {n r : ℕ} (J : Matrix (Fin n) (Fin r) ℂ) (hJ : Jᴴ * J = 1)
include hJ

lemma hat_J (W : Op (Fin r)) : (J * W * Jᴴ + (1 - J * Jᴴ)) * J = J * W := by
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ, Matrix.mul_one]
  try abel

lemma hat_comm (W : Op (Fin r)) :
    (J * W * Jᴴ + (1 - J * Jᴴ)) * (J * Jᴴ) = (J * Jᴴ) * (J * W * Jᴴ + (1 - J * Jᴴ)) := by
  have h1 : ∀ {k : Type} [Fintype k] (Z : Matrix (Fin r) k ℂ), Jᴴ * (J * Z) = Z := by
    intro k _ Z; rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, h1]
  try abel

lemma hat_mem (W : Matrix.unitaryGroup (Fin r) ℂ) :
    J * (W : Op (Fin r)) * Jᴴ + (1 - J * Jᴴ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hW : (W : Op (Fin r))ᴴ * (W : Op (Fin r)) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp W.2
    rwa [Matrix.star_eq_conjTranspose] at this
  have h1 : ∀ {k : Type} [Fintype k] (Z : Matrix (Fin r) k ℂ), Jᴴ * (J * Z) = Z := by
    intro k _ Z; rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h2 : ∀ {k : Type} [Fintype k] (Z : Matrix (Fin r) k ℂ),
      (W : Op (Fin r))ᴴ * ((W : Op (Fin r)) * Z) = Z := by
    intro k _ Z; rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1, h2]
  abel

end Hat

/-! ### linear maps -/

lemma kron_eq {a b c e : Type} (A : Matrix a b ℂ) (B : Matrix c e ℂ) :
    Matrix.kronecker A B = Matrix.kroneckerMap (· * ·) A B := rfl

def conjL {a b : Type} [Fintype b] (K : Matrix a b ℂ) : Matrix b b ℂ →ₗ[ℂ] Matrix a a ℂ where
  toFun Z := K * Z * Kᴴ
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma conjL_apply {a b : Type} [Fintype b] (K : Matrix a b ℂ) (Z : Op b) :
    conjL K Z = K * Z * Kᴴ := rfl

def kronR {a b c e : Type} (C : Matrix c e ℂ) : Matrix a b ℂ →ₗ[ℂ] Matrix (a × c) (b × e) ℂ where
  toFun Z := Matrix.kronecker Z C
  map_add' Y Z := by simp only [kron_eq, Matrix.add_kronecker]
  map_smul' z Y := by simp only [kron_eq, Matrix.smul_kronecker, RingHom.id_apply]

/-! ### the twirl over `U(n)` acting on both factors -/

section Twirl
variable {n : ℕ} {L M : YoungDiagram} (b : SchurBasis L n) (c : SchurBasis M n)

def qq (A : Op (Fin n)) : Op (SchurIndex L n × SchurIndex M n) :=
  Matrix.kronecker (q L b A) (q M c A)

lemma qq_mul (A B : Op (Fin n)) : qq b c (A * B) = qq b c A * qq b c B := by
  simp only [qq, kron_eq, (q_hom L n b).1, (q_hom M n c).1, Matrix.mul_kronecker_mul]

lemma qq_conj (A : Op (Fin n)) : qq b c Aᴴ = (qq b c A)ᴴ := by
  simp only [qq, kron_eq, (q_hom L n b).2.2.1, (q_hom M n c).2.2.1, Matrix.conjTranspose_kronecker]

lemma qq_cont : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ => qq b c (U : Op (Fin n)) :=
  continuous_kron ((q_hom L n b).2.2.2.comp continuous_subtype_val)
    ((q_hom M n c).2.2.2.comp continuous_subtype_val)

lemma conj_cont (Y : Op (SchurIndex L n × SchurIndex M n)) :
    Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      qq b c (U : Op (Fin n)) * Y * (qq b c (U : Op (Fin n)))ᴴ :=
  ((qq_cont b c).matrix_mul continuous_const).matrix_mul (qq_cont b c).matrix_conjTranspose

def T : Op (SchurIndex L n × SchurIndex M n) →ₗ[ℂ] Op (SchurIndex L n × SchurIndex M n) where
  toFun Y := ∫ U, qq b c (U : Op (Fin n)) * Y * (qq b c (U : Op (Fin n)))ᴴ ∂haar n
  map_add' Y Z := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    exact integral_add' _ _ _ (conj_cont b c Y) (conj_cont b c Z)
  map_smul' z Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    exact integral_smul (μ := haar n) z (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      qq b c (U : Op (Fin n)) * Y * (qq b c (U : Op (Fin n)))ᴴ)

lemma T_apply (Y : Op (SchurIndex L n × SchurIndex M n)) :
    T b c Y = ∫ U, qq b c (U : Op (Fin n)) * Y * (qq b c (U : Op (Fin n)))ᴴ ∂haar n := rfl

lemma T_inv (W : Matrix.unitaryGroup (Fin n) ℂ) (Y : Op (SchurIndex L n × SchurIndex M n)) :
    T b c (qq b c (W : Op (Fin n)) * Y * (qq b c (W : Op (Fin n)))ᴴ) = T b c Y := by
  rw [T_apply, T_apply]
  have h : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      qq b c (U : Op (Fin n)) * (qq b c (W : Op (Fin n)) * Y * (qq b c (W : Op (Fin n)))ᴴ) *
        (qq b c (U : Op (Fin n)))ᴴ =
      (fun V : Matrix.unitaryGroup (Fin n) ℂ =>
        qq b c (V : Op (Fin n)) * Y * (qq b c (V : Op (Fin n)))ᴴ) (U * W) := by
    intro U
    simp only [Submonoid.coe_mul, qq_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  exact haar_mul_right n (E := Op (SchurIndex L n × SchurIndex M n)) (fun V : Matrix.unitaryGroup (Fin n) ℂ =>
        qq b c (V : Op (Fin n)) * Y * (qq b c (V : Op (Fin n)))ᴴ) W

lemma schurIntegral_eq (r : ℕ) :
    schurIntegral r L M b c =
      T b c (Matrix.kronecker (q L b (baseProjector n r)) (q M c (baseProjector n r))) := by
  rw [T_apply]
  unfold schurIntegral rotatedProjector
  congr 1
  funext U
  change qq b c _ = _
  rw [qq_mul, qq_mul, qq_conj]
  rfl

end Twirl

/-! ### heights and nonvanishing of `schurCount` -/

lemma height_le_iff (Y : YoungDiagram) (k : ℕ) : height Y ≤ k ↔ Y.rowLen k = 0 := by
  have h := (YoungDiagram.mem_iff_lt_colLen (μ := Y) (i := k) (j := 0)).symm.trans
    (YoungDiagram.mem_iff_lt_rowLen (μ := Y) (i := k) (j := 0))
  unfold height
  constructor
  · intro hk; by_contra hne; have := h.mpr (Nat.pos_of_ne_zero hne); omega
  · intro hk; by_contra hne; have := h.mp (by omega); omega

lemma height_of_branch {d r : ℕ} (hr : 1 ≤ r) {L L' : YoungDiagram} (h : L' ∈ branches d L)
    (hh : height L' ≤ r - 1) : height L ≤ r := by
  have hi := ((Finset.mem_filter.mp h).2 (r-1)).1
  rw [height_le_iff] at hh ⊢
  have : r - 1 + 1 = r := by omega
  rw [this, hh] at hi
  omega

lemma schurCount_ne_zero (Y : YoungDiagram) (t : ℕ) (h : height Y ≤ t) : schurCount Y t ≠ 0 := by
  have hlt : ∀ c : Cell Y, c.val.1 < t := by
    intro c
    have h1 : (c.val.1, 0) ∈ Y := Y.up_left_mem le_rfl (Nat.zero_le _) c.2
    have := YoungDiagram.mem_iff_lt_colLen.mp h1
    unfold height at h
    omega
  let T0 : Cell Y → Fin t := fun c => ⟨c.val.1, hlt c⟩
  have hT : IsSSYT Y t T0 := by
    constructor
    · intro a b hab _
      simp [T0, hab]
    · intro a b _ hab
      simp [T0, Fin.lt_def, hab]
  unfold schurCount
  have : Nonempty {T : Cell Y → Fin t // IsSSYT Y t T} := ⟨⟨T0, hT⟩⟩
  exact Fintype.card_ne_zero

lemma kron_sum {ι a b c e : Type} (S : Finset ι) (A : Matrix a b ℂ) (B : ι → Matrix c e ℂ) :
    Matrix.kronecker A (∑ i ∈ S, B i) = ∑ i ∈ S, Matrix.kronecker A (B i) := by
  ext x y
  simp [kron_eq, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma conj_kron {a b c e : Type} [Fintype b] [Fintype e] (A : Matrix a b ℂ) (B : Matrix c e ℂ)
    (Z : Op b) (W : Op e) :
    Matrix.kronecker (A * Z * Aᴴ) (B * W * Bᴴ) =
      Matrix.kronecker A B * Matrix.kronecker Z W * (Matrix.kronecker A B)ᴴ := by
  simp only [kron_eq, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

lemma conj_cont' {n : ℕ} {a : Type} [Fintype a] (f : Op (Fin n) → Op a) (hf : Continuous f)
    (Y : Op a) :
    Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      f (U : Op (Fin n)) * Y * (f (U : Op (Fin n)))ᴴ :=
  (((hf.comp continuous_subtype_val).matrix_mul continuous_const).matrix_mul
    (hf.comp continuous_subtype_val).matrix_conjTranspose)

lemma kc_apply {a b c e : Type} [Fintype b] (K : Matrix a b ℂ) (C : Matrix c e ℂ) (Z : Op b) :
    (kronR C ∘ₗ conjL K) Z = Matrix.kronecker (K * Z * Kᴴ) C := rfl

theorem main (d r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d+1)
    (L M : YoungDiagram) (hL : height L ≤ d+1) (hM : height M ≤ d+1)
    (E : BranchFamily d L) (G : BranchFamily d M)
    (hE : IsBranchFamily d L E) (hG : IsBranchFamily d M G)
    (L' : {L' : YoungDiagram // L' ∈ branches d L}) (hL'r : height L'.val ≤ r-1) :
    schurIntegral r L M (schurBasis L (d+1)) (schurBasis M (d+1)) =
      ((schurCount L r : ℂ) / schurCount L'.val (r-1)) •
        ∑ M' : {M' : YoungDiagram // M' ∈ branches d M},
          lift E G L' M' (schurIntegral (r-1) L'.val M'.val
            (schurBasis L'.val d) (schurBasis M'.val d)) := by
  have hr1 : r - 1 ≤ d := by omega
  have hP : baseProjector (d+1) r = embedMatrix d (baseProjector d (r-1)) :=
    baseProjector_succ d r hr
  obtain ⟨hEint, -, -⟩ := branch_family_props d L hL E hE
  obtain ⟨hGint, -, hGsum⟩ := branch_family_props d M hM G hG
  obtain ⟨QL, hQL⟩ : ∃ x, x = q L (schurBasis L (d+1)) (baseProjector (d+1) r) := ⟨_, rfl⟩
  obtain ⟨QM, hQM⟩ : ∃ x, x = q M (schurBasis M (d+1)) (baseProjector (d+1) r) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ x, x = q L'.val (schurBasis L'.val d) (baseProjector d (r-1)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ x, x = E L' * Q' * (E L')ᴴ := ⟨_, rfl⟩
  -- elementary facts on `Q'`, `QL`, `X`
  have hQ'h : Q'ᴴ = Q' := by
    rw [hQ', ← (q_hom L'.val d _).2.2.1, baseProjector_herm]
  have hQ'i : Q' * Q' = Q' := by
    rw [hQ', ← (q_hom L'.val d _).1, baseProjector_idem]
  have hQLh : QLᴴ = QL := by
    rw [hQL, ← (q_hom L (d+1) _).2.2.1, baseProjector_herm]
  have hQLE : QL * E L' = E L' * Q' := by
    rw [hQL, hQ', hP]; exact hEint L' _
  have hEQL : (E L')ᴴ * QL = Q' * (E L')ᴴ := by
    have h := congrArg Matrix.conjTranspose hQLE
    simpa only [Matrix.conjTranspose_mul, hQLh, hQ'h] using h
  have hXQL : X * QL = X := by
    rw [hX, Matrix.mul_assoc, hEQL, ← Matrix.mul_assoc, Matrix.mul_assoc (E L'), hQ'i]
  have hQLX : QL * X = X := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQLE, Matrix.mul_assoc (E L') Q' Q', hQ'i]
  -- traces
  obtain ⟨K', hK'K', hK'P, -⟩ := q_isometry_natural L'.val d (r-1) (schurBasis L'.val d)
    (schurBasis L'.val (r-1)) (lastIso d (r-1)) (lastIso_isometry d (r-1) hr1)
  have hK'Q : K' * K'ᴴ = Q' := by rw [hK'P, lastIso_proj d (r-1) hr1, hQ']
  have htrQ' : Q'.trace = (schurCount L'.val (r-1) : ℂ) := by
    rw [← hK'Q, Matrix.trace_mul_comm, hK'K', Matrix.trace_one, Fintype.card_fin,
      schurModule_finrank]
  have htrX : X.trace = (schurCount L'.val (r-1) : ℂ) := by
    rw [hX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hE L').1, Matrix.one_mul, htrQ']
  -- the isometry onto the last `r` coordinates and its Schur functor image `K`
  have hJ : (lastIso (d+1) r)ᴴ * lastIso (d+1) r = 1 := lastIso_isometry (d+1) r hrd
  have hJP : lastIso (d+1) r * (lastIso (d+1) r)ᴴ = baseProjector (d+1) r :=
    lastIso_proj (d+1) r hrd
  obtain ⟨K, hKK, hKP, hKint⟩ := q_isometry_natural L (d+1) r (schurBasis L (d+1))
    (schurBasis L r) (lastIso (d+1) r) hJ
  have hKQ : K * Kᴴ = QL := by rw [hKP, hJP, hQL]
  obtain ⟨Y, hY⟩ : ∃ x, x = Kᴴ * X * K := ⟨_, rfl⟩
  have htrY : Y.trace = (schurCount L'.val (r-1) : ℂ) := by
    rw [hY, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hKQ, hQLX, htrX]
  have hXK : K * Y * Kᴴ = X := by
    calc K * Y * Kᴴ = (K * Kᴴ) * X * (K * Kᴴ) := by simp only [hY, Matrix.mul_assoc]
      _ = X := by rw [hKQ, hQLX, hXQL]
  -- Eq. (13): the `U(r)`-twirl
  have hs : (schurCount L r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (schurCount_ne_zero L r (height_of_branch hr L'.2 hL'r))
  have hs' : (schurCount L'.val (r-1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (schurCount_ne_zero _ _ hL'r)
  set cr := schurBasis L r
  have hfc : Continuous fun W : Matrix.unitaryGroup (Fin r) ℂ =>
      q L cr (W : Op (Fin r)) * Y * (q L cr (W : Op (Fin r)))ᴴ :=
    conj_cont' _ (q_hom L r cr).2.2.2 Y
  have h13 : (kronR QM ∘ₗ conjL K) (∫ W, q L cr (W : Op (Fin r)) * Y * (q L cr (W : Op (Fin r)))ᴴ ∂haar r) =
      ((schurCount L'.val (r-1) : ℂ) / schurCount L r) • Matrix.kronecker QL QM := by
    rw [q_twirl L r cr Y, htrY]
    rw [kc_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hKQ, kron_eq, kron_eq,
      Matrix.smul_kronecker]
  have hpt : ∀ W : Matrix.unitaryGroup (Fin r) ℂ,
      (kronR QM ∘ₗ conjL K) (q L cr (W : Op (Fin r)) * Y * (q L cr (W : Op (Fin r)))ᴴ) =
        qq (schurBasis L (d+1)) (schurBasis M (d+1))
            (lastIso (d+1) r * (W : Op (Fin r)) * (lastIso (d+1) r)ᴴ + (1 - lastIso (d+1) r * (lastIso (d+1) r)ᴴ)) *
          Matrix.kronecker X QM *
          (qq (schurBasis L (d+1)) (schurBasis M (d+1))
            (lastIso (d+1) r * (W : Op (Fin r)) * (lastIso (d+1) r)ᴴ + (1 - lastIso (d+1) r * (lastIso (d+1) r)ᴴ)))ᴴ := by
    intro W
    have hmem := hat_mem (lastIso (d+1) r) hJ W
    obtain ⟨Wh, hWh⟩ : ∃ x, x = lastIso (d+1) r * (W : Op (Fin r)) * (lastIso (d+1) r)ᴴ +
        (1 - lastIso (d+1) r * (lastIso (d+1) r)ᴴ) := ⟨_, rfl⟩
    rw [← hWh] at hmem ⊢
    have h1 : q L (schurBasis L (d+1)) Wh * K = K * q L cr (W : Op (Fin r)) :=
      hKint _ _ (by rw [hWh]; exact hat_J _ hJ _)
    have hWP : Wh * baseProjector (d+1) r * Whᴴ = baseProjector (d+1) r := by
      have hc := hat_comm (lastIso (d+1) r) hJ (W : Op (Fin r))
      rw [← hWh, hJP] at hc
      have hu : Wh * Whᴴ = 1 := by
        have := Matrix.mem_unitaryGroup_iff.mp hmem
        rwa [Matrix.star_eq_conjTranspose] at this
      rw [hc, Matrix.mul_assoc, hu, Matrix.mul_one]
    have h2 : q M (schurBasis M (d+1)) Wh * QM * (q M (schurBasis M (d+1)) Wh)ᴴ = QM := by
      rw [hQM, ← (q_hom M (d+1) _).2.2.1, ← (q_hom M (d+1) _).1, ← (q_hom M (d+1) _).1, hWP]
    have h3 : q L (schurBasis L (d+1)) Wh * X * (q L (schurBasis L (d+1)) Wh)ᴴ =
        K * (q L cr (W : Op (Fin r)) * Y * (q L cr (W : Op (Fin r)))ᴴ) * Kᴴ := by
      rw [← hXK]
      calc q L (schurBasis L (d+1)) Wh * (K * Y * Kᴴ) * (q L (schurBasis L (d+1)) Wh)ᴴ
          = (q L (schurBasis L (d+1)) Wh * K) * Y * (q L (schurBasis L (d+1)) Wh * K)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [kc_apply]
    unfold qq
    simp only [kron_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [h2, h3]
  have hstep2 : ((schurCount L'.val (r-1) : ℂ) / schurCount L r) •
      T (schurBasis L (d+1)) (schurBasis M (d+1)) (Matrix.kronecker QL QM) =
      T (schurBasis L (d+1)) (schurBasis M (d+1)) (Matrix.kronecker X QM) := by
    rw [← map_smul, ← h13]
    have hl := integral_linmap (haar r) (T (schurBasis L (d+1)) (schurBasis M (d+1)) ∘ₗ (kronR QM ∘ₗ conjL K)) _ hfc
    rw [LinearMap.comp_apply] at hl
    rw [← hl]
    have hc : ∀ W : Matrix.unitaryGroup (Fin r) ℂ,
        (T (schurBasis L (d+1)) (schurBasis M (d+1)) ∘ₗ (kronR QM ∘ₗ conjL K))
          (q L cr (W : Op (Fin r)) * Y * (q L cr (W : Op (Fin r)))ᴴ) =
        T (schurBasis L (d+1)) (schurBasis M (d+1)) (Matrix.kronecker X QM) := by
      intro W
      rw [LinearMap.comp_apply, hpt W]
      exact T_inv _ _ ⟨_, hat_mem (lastIso (d+1) r) hJ W⟩ _
    simp_rw [hc]
    exact integral_const' _ _
  -- expansion of `QM` along the branching of `M`
  have hQMsum : QM = ∑ M' : {M' : YoungDiagram // M' ∈ branches d M},
      G M' * q M'.val (schurBasis M'.val d) (baseProjector d (r-1)) * (G M')ᴴ := by
    calc QM = QM * ∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, G M' * (G M')ᴴ := by
          rw [hGsum, Matrix.mul_one]
      _ = ∑ M' : {M' : YoungDiagram // M' ∈ branches d M}, QM * G M' * (G M')ᴴ := by
          rw [Finset.mul_sum]; simp only [Matrix.mul_assoc]
      _ = _ := by
          refine Finset.sum_congr rfl fun M' _ => ?_
          rw [hQM, hP, hGint M' _]
  have hkron : Matrix.kronecker X QM = ∑ M' : {M' : YoungDiagram // M' ∈ branches d M},
      Matrix.kronecker (E L') (G M') *
        Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) *
        (Matrix.kronecker (E L') (G M'))ᴴ := by
    rw [hQMsum, kron_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [hX, conj_kron]
  -- each lift collapses the inner `U(d)` integral
  have hlift : ∀ M' : {M' : YoungDiagram // M' ∈ branches d M},
      lift E G L' M' (schurIntegral (r-1) L'.val M'.val
          (schurBasis L'.val d) (schurBasis M'.val d)) =
        T (schurBasis L (d+1)) (schurBasis M (d+1))
          (Matrix.kronecker (E L') (G M') *
            Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) *
            (Matrix.kronecker (E L') (G M'))ᴴ) := by
    intro M'
    obtain ⟨H, hH⟩ : ∃ x, x = Matrix.kronecker (E L') (G M') := ⟨_, rfl⟩
    rw [← hH]
    have hlift_eq : ∀ Z, lift E G L' M' Z = T (schurBasis L (d+1)) (schurBasis M (d+1)) (H * Z * Hᴴ) := by
      intro Z
      unfold lift
      rw [T_apply, hH]
      congr 1
      funext U
      simp only [qq, Matrix.mul_assoc]
    rw [hlift_eq, schurIntegral_eq, ← hQ']
    change (T _ _) ((conjL H) (T (schurBasis L'.val d) (schurBasis M'.val d) _)) = _
    rw [T_apply (schurBasis L'.val d) (schurBasis M'.val d)]
    have hl := integral_linmap (haar d) (T (schurBasis L (d+1)) (schurBasis M (d+1)) ∘ₗ conjL H) _
      (conj_cont (schurBasis L'.val d) (schurBasis M'.val d)
        (Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1)))))
    rw [LinearMap.comp_apply] at hl
    rw [← hl]
    have hc : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
        (T (schurBasis L (d+1)) (schurBasis M (d+1)) ∘ₗ conjL H)
          (qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)) *
            Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) *
            (qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)))ᴴ) =
        T (schurBasis L (d+1)) (schurBasis M (d+1))
          (H * Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) * Hᴴ) := by
      intro V
      have hHV : H * qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)) =
          qq (schurBasis L (d+1)) (schurBasis M (d+1)) (embedMatrix d (V : Op (Fin d))) * H := by
        rw [hH]
        unfold qq
        simp only [kron_eq, ← Matrix.mul_kronecker_mul]
        rw [(hE L').2 V, (hG M').2 V]
      rw [LinearMap.comp_apply, conjL_apply]
      have e : H * (qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)) *
            Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) *
            (qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)))ᴴ) * Hᴴ =
          qq (schurBasis L (d+1)) (schurBasis M (d+1)) (embedMatrix d (V : Op (Fin d))) *
            (H * Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) * Hᴴ) *
            (qq (schurBasis L (d+1)) (schurBasis M (d+1)) (embedMatrix d (V : Op (Fin d))))ᴴ := by
        calc _ = (H * qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d))) *
              Matrix.kronecker Q' (q M'.val (schurBasis M'.val d) (baseProjector d (r-1))) *
              (H * qq (schurBasis L'.val d) (schurBasis M'.val d) (V : Op (Fin d)))ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [hHV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [e]
      exact T_inv _ _ ⟨_, embedMatrix_mem d V⟩ _
    simp_rw [hc]
    exact integral_const' _ _
  -- assembly
  rw [schurIntegral_eq (schurBasis L (d+1)) (schurBasis M (d+1)) r, ← hQL, ← hQM,
    Finset.sum_congr rfl (fun M' _ => hlift M'), ← map_sum, ← hkron, ← hstep2, smul_smul]
  have h1 : ((schurCount L r : ℂ) / schurCount L'.val (r-1)) *
      ((schurCount L'.val (r-1) : ℂ) / schurCount L r) = 1 := by
    field_simp
  rw [h1, one_smul]

end MixedCloning.Optimal.L22

open MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (d r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d+1)
    (L M : YoungDiagram) (hL : height L ≤ d+1) (hM : height M ≤ d+1)
    (E : BranchFamily d L) (G : BranchFamily d M)
    (hE : IsBranchFamily d L E) (hG : IsBranchFamily d M G)
    (L' : {L' : YoungDiagram // L' ∈ branches d L}) (hL'r : height L'.val ≤ r-1) :
    schurIntegral r L M (schurBasis L (d+1)) (schurBasis M (d+1)) =
      ((schurCount L r : ℂ) / schurCount L'.val (r-1)) •
        ∑ M' : {M' : YoungDiagram // M' ∈ branches d M},
          lift E G L' M' (schurIntegral (r-1) L'.val M'.val
            (schurBasis L'.val d) (schurBasis M'.val d)) :=
  MixedCloning.Optimal.L22.main d r hr hrd L M hL hM E G hE hG L' hL'r
