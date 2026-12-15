-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P29.finite_group_permutation_code
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:06:24.902195+00:00
-- url     : https://prove2.me/submissions/e5b40524-8198-4f34-8897-2247c7b30670

import Definitions.hex_17.hex_ef.Def_QAlgorithms_Papers_Independent_Extend50_P29

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P29

def tensG {A P Q : Type} [Fintype A] [Fintype P] (Φ : Superop P Q) : Superop (A → P) (A → Q) :=
  fun X y z => ∑ x : A → P, ∑ x' : A → P, X x x' * ∏ a, Φ (Matrix.single (x a) (x' a) 1) (y a) (z a)

lemma kraus_single {m : ℕ} {P Q : Type} [Fintype P] [Fintype Q] (K : Fin m → Matrix Q P ℂ)
    (u u' : P) (q q' : Q) :
    krausApply K (Matrix.single u u' 1) q q' = ∑ j, K j q u * conj (K j q' u') := by
  simp [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
    ite_and, Finset.sum_ite_eq]

lemma tensG_channel {A P Q : Type} [Fintype A] [Fintype P] [Fintype Q]
    (Φ : Superop P Q) (hΦ : IsChannel Φ) : IsChannel (tensG (A := A) Φ) := by
  obtain ⟨m, K, hK, hΦ⟩ := hΦ
  let KK : (A → Fin m) → Matrix (A → Q) (A → P) ℂ := fun f => Matrix.of fun y x => ∏ a, K (f a) (y a) (x a)
  let e := Fintype.equivFin (A → Fin m)
  refine ⟨Fintype.card (A → Fin m), fun j => KK (e.symm j), ?_, ?_⟩
  · unfold IsKrausFamily
    rw [Equiv.sum_comp e.symm (fun f => (KK f)ᴴ * KK f)]
    ext x x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, KK, Matrix.of_apply]
    have hK' : ∀ u u' : P, ∑ j, ∑ q, star (K j q u) * K j q u' = if u = u' then 1 else 0 := by
      intro u u'
      have := congrFun (congrFun hK u) u'
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    calc ∑ f : A → Fin m, ∑ y : A → Q, star (∏ a, K (f a) (y a) (x a)) * ∏ a, K (f a) (y a) (x' a)
        = ∑ f : A → Fin m, ∑ y : A → Q, ∏ a, (star (K (f a) (y a) (x a)) * K (f a) (y a) (x' a)) := by
          simp [Finset.prod_mul_distrib]
      _ = ∑ f : A → Fin m, ∏ a, ∑ q, (star (K (f a) q (x a)) * K (f a) q (x' a)) := by
          congr 1; funext f
          rw [Fintype.prod_sum (fun a q => star (K (f a) q (x a)) * K (f a) q (x' a))]
      _ = ∏ a, ∑ j, ∑ q, (star (K j q (x a)) * K j q (x' a)) := by
          rw [Fintype.prod_sum (fun a j => ∑ q, (star (K j q (x a)) * K j q (x' a)))]
      _ = ∏ a, (if x a = x' a then (1:ℂ) else 0) := by simp only [hK']
      _ = (1 : Matrix (A → P) (A → P) ℂ) x x' := by
          rw [Finset.prod_boole, Matrix.one_apply]
          simp [funext_iff]
  · intro X
    ext y z
    simp only [tensG, hΦ, kraus_single]
    simp only [krausApply, Matrix.sum_apply]
    rw [Equiv.sum_comp e.symm (fun f : A → Fin m => (KK f * X * (KK f)ᴴ) y z)]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, KK, Matrix.of_apply, Fintype.prod_sum,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [star_prod, Finset.prod_mul_distrib]
    simp only [Complex.star_def]
    ring

lemma channel_reindex_out {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
    (Φ : Superop ι κ) (hΦ : IsChannel Φ) (e : κ' ≃ κ) :
    IsChannel (fun X => (Φ X).submatrix e e) := by
  obtain ⟨m, K, hK, hΦ⟩ := hΦ
  refine ⟨m, fun j => (K j).submatrix e id, ?_, ?_⟩
  · unfold IsKrausFamily at *
    rw [← hK]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro X
    ext y z
    simp [hΦ, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma channel_reindex_in {ι ι' κ : Type} [Fintype ι] [Fintype κ] [Fintype ι']
    (Φ : Superop ι κ) (hΦ : IsChannel Φ) (e : ι ≃ ι') :
    IsChannel (fun X : Matrix ι' ι' ℂ => Φ (X.submatrix e e)) := by
  obtain ⟨m, K, hK, hΦ⟩ := hΦ
  refine ⟨m, fun j => (K j).submatrix id e.symm, ?_, ?_⟩
  · unfold IsKrausFamily at *
    ext x x'
    have := congrFun (congrFun hK (e.symm x)) (e.symm x')
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id,
      Matrix.one_apply] at this ⊢
    rw [this]
    simp
  · intro X
    ext y z
    simp only [hΦ, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply Fintype.sum_equiv e
    intro x
    simp only [Equiv.symm_apply_apply, Finset.sum_mul]
    apply Fintype.sum_equiv e
    intro x1
    simp

lemma perm_conj {α β : Type} {_ : Fintype β} (P : Matrix α β ℂ) (f : α → β)
    (hP : ∀ x y, P x y = if y = f x then 1 else 0) (M : Matrix β β ℂ) (y z : α) :
    (P * M * Pᴴ) y z = M (f y) (f z) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hP]

lemma cp_apply {G A I : Type} [Group G] [MulAction G A] (g : G) (x y : A → I) :
    copyPermutation (A := A) (I := I) g x y = if y = (fun a => x (g • a)) then 1 else 0 := by
  simp only [copyPermutation]
  congr 1
  apply propext
  constructor
  · rintro rfl; funext a; simp
  · rintro rfl; funext a; simp

lemma cpH_apply {G A I : Type} [Group G] [MulAction G A] (g : G) (x y : A → I) :
    (copyPermutation (A := A) (I := I) g)ᴴ x y = if y = (fun a => x (g⁻¹ • a)) then 1 else 0 := by
  simp only [Matrix.conjTranspose_apply, copyPermutation]
  split_ifs <;> simp_all

lemma ltm_cp_apply {G A H : Type} [Group G] [MulAction G A] {n : ℕ} (g : G) (y w : Fin n → A → H) :
    localTensorMatrix (fun (_ : Fin n) => copyPermutation (A := A) (I := H) g) y w =
      if w = (fun i a => y i (g • a)) then 1 else 0 := by
  simp only [localTensorMatrix, cp_apply]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp [funext_iff]

lemma tensorEncoding_eq {A I H : Type} [Fintype A] [Fintype I] {n : ℕ}
    (E0 : Superop I (Fin n → H)) (X : Matrix (A → I) (A → I) ℂ) :
    tensorEncoding (A := A) E0 X =
      (tensG E0 X).submatrix (Equiv.piComm (fun (_ : Fin n) (_ : A) => H))
        (Equiv.piComm (fun (_ : Fin n) (_ : A) => H)) := rfl

lemma cov_entry {G A I H : Type} [Group G] [MulAction G A] [Fintype A] [Fintype I] {n : ℕ}
    (E0 : Superop I (Fin n → H)) (g : G) (ρ : Matrix (A → I) (A → I) ℂ) (y z : Fin n → A → H) :
    tensorEncoding (A := A) E0 (fun x x' => ρ (fun a => x (g⁻¹ • a)) (fun a => x' (g⁻¹ • a)))
      (fun i a => y i (g • a)) (fun i a => z i (g • a)) = tensorEncoding E0 ρ y z := by
  let τ : (A → I) ≃ (A → I) := Equiv.arrowCongr (MulAction.toPerm g) (Equiv.refl I)
  have hτ : ∀ x : A → I, τ x = fun a => x (g⁻¹ • a) := fun x => rfl
  simp only [tensorEncoding]
  apply Fintype.sum_equiv τ
  intro x
  apply Fintype.sum_equiv τ
  intro x'
  rw [hτ, hτ]
  congr 1
  apply Fintype.prod_equiv (MulAction.toPerm g)
  intro a
  simp [MulAction.toPerm_apply]

theorem perm_covariant {G A I H : Type} [Group G] [Fintype G] [Fintype A] [MulAction G A]
    [Fintype I] [Nonempty I] [Fintype H] [Nonempty H] {n : ℕ}
    (E0 : Superop I (Fin n → H)) :
    ErasureCovariant (H := fun _ : Fin n => A → H)
      (fun g : G => copyPermutation (A := A) (I := I) g)
      (fun (g : G) (_ : Fin n) => copyPermutation (A := A) (I := H) g) (tensorEncoding (A := A) E0) := by
  intro g ρ _
  ext y z
  simp only [rotatedEncoding, conjSuperop]
  rw [perm_conj _ (fun y i a => y i (g • a)) (fun x y => by rw [ltm_cp_apply]; split_ifs <;> rfl)]
  have h2 : (copyPermutation (A := A) (I := I) g)ᴴ * ρ * (copyPermutation (A := A) (I := I) g)ᴴᴴ =
      fun x x' => ρ (fun a => x (g⁻¹ • a)) (fun a => x' (g⁻¹ • a)) := by
    ext x x'
    rw [perm_conj _ (fun x a => x (g⁻¹ • a)) (fun x y => by rw [cpH_apply])]
  rw [h2, cov_entry]

lemma double_prod_sum {A P Q : Type} [Fintype A] [Fintype P] [Fintype Q]
    (f : A → P → Q → ℂ) :
    ∑ w : A → P, ∑ w' : A → Q, ∏ a, f a (w a) (w' a) = ∏ a, ∑ p, ∑ p', f a p p' := by
  rw [Fintype.prod_sum (fun a p => ∑ p', f a p p')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_sum (fun a p' => f a (w a) p')]

lemma sum4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma sum3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma chan_lin {P Q : Type} [Fintype P] [Fintype Q] (Φ : Superop P Q) (hΦ : IsChannel Φ)
    (M : Matrix P P ℂ) (q q' : Q) :
    Φ M q q' = ∑ p, ∑ p', M p p' * Φ (Matrix.single p p' 1) q q' := by
  obtain ⟨m, K, -, hΦ⟩ := hΦ
  simp only [hΦ, kraus_single]
  simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum3]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def]; ring

lemma tensG_comp {A P Q S : Type} [Fintype A] [Fintype P] [Fintype Q] [Fintype S]
    (Φ : Superop Q S) (Ψ : Superop P Q)
    (hΦ : ∀ M q q', Φ M q q' = ∑ p, ∑ p', M p p' * Φ (Matrix.single p p' 1) q q')
    (X : Matrix (A → P) (A → P) ℂ) :
    tensG (A := A) Φ (tensG Ψ X) = tensG (fun M => Φ (Ψ M)) X := by
  ext y z
  simp only [tensG]
  have hR : ∀ x x' : A → P, ∏ a, Φ (Ψ (Matrix.single (x a) (x' a) 1)) (y a) (z a) =
      ∑ w : A → Q, ∑ w' : A → Q, (∏ a, Ψ (Matrix.single (x a) (x' a) 1) (w a) (w' a)) *
        ∏ a, Φ (Matrix.single (w a) (w' a) 1) (y a) (z a) := by
    intro x x'
    simp only [← Finset.prod_mul_distrib]
    rw [double_prod_sum (fun a p p' => Ψ (Matrix.single (x a) (x' a) 1) p p' *
      Φ (Matrix.single p p' 1) (y a) (z a))]
    exact Finset.prod_congr rfl fun a _ => hΦ _ _ _
  simp only [hR, Finset.sum_mul, Finset.mul_sum]
  rw [sum4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  ring

lemma tensG_id {A P : Type} [Fintype A] [Fintype P] (Φ : Superop P P)
    (hΦ : ∀ u u', Φ (Matrix.single u u' 1) = Matrix.single u u' 1)
    (X : Matrix (A → P) (A → P) ℂ) : tensG (A := A) Φ X = X := by
  ext y z
  simp only [tensG, hΦ, Matrix.single_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    rw [Finset.prod_eq_zero_iff.2]
    · simp
    · obtain ⟨a, ha⟩ : ∃ a, b a ≠ z a := by
        by_contra h; push_neg at h; exact hb (funext h)
      exact ⟨a, Finset.mem_univ _, by simp [ha]⟩
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun x' _ => ?_
    rw [Finset.prod_eq_zero_iff.2]
    · simp
    · obtain ⟨a, ha⟩ : ∃ a, b a ≠ y a := by
        by_contra h; push_neg at h; exact hb (funext h)
      exact ⟨a, Finset.mem_univ _, by simp [ha]⟩
  · simp

lemma ptrace_prod_aux {A H : Type} [Fintype A] [Fintype H] {n : ℕ} (R : Finset (Fin n))
    (M : A → (Fin n → H) → (Fin n → H) → ℂ) (W W' : A → {i // i ∈ R} → H) :
    (∑ y : Fin n → A → H, ∑ z : Fin n → A → H,
      if (∀ i : {i // i ∈ R}, y i.val = fun a => W a i) ∧
         (∀ i : {i // i ∈ R}, z i.val = fun a => W' a i) ∧
         (∀ i, i ∉ R → y i = z i) then ∏ a, M a (fun i => y i a) (fun i => z i a) else 0) =
    ∏ a, ∑ s : Fin n → H, ∑ t : Fin n → H,
      if (∀ i : {i // i ∈ R}, s i.val = W a i) ∧
         (∀ i : {i // i ∈ R}, t i.val = W' a i) ∧
         (∀ i, i ∉ R → s i = t i) then M a s t else 0 := by
  rw [← double_prod_sum]
  let e := Equiv.piComm (fun (_ : Fin n) (_ : A) => H)
  apply Fintype.sum_equiv e
  intro y
  apply Fintype.sum_equiv e
  intro z
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; intro a
    simp only [e, Equiv.piComm_apply]
    exact ⟨fun i => congrFun (h1.1 i) a, fun i => congrFun (h1.2.1 i) a,
      fun i hi => congrFun (h1.2.2 i hi) a⟩
  · exfalso; apply h1
    simp only [e, Equiv.piComm_apply] at h2
    exact ⟨fun i => funext fun a => (h2 a).1 i, fun i => funext fun a => (h2 a).2.1 i,
      fun i hi => funext fun a => (h2 a).2.2 i hi⟩
  · rfl

lemma ptrace_prod {A H : Type} [Fintype A] [Fintype H] {n : ℕ} (R : Finset (Fin n))
    (M : A → (Fin n → H) → (Fin n → H) → ℂ) (W W' : A → {i // i ∈ R} → H) :
    dependentRegisterTrace (H := fun _ : Fin n => A → H) R
      (fun y z => ∏ a, M a (fun i => y i a) (fun i => z i a))
      (fun i a => W a i) (fun i a => W' a i) =
    ∏ a, dependentRegisterTrace (H := fun _ : Fin n => H) R (M a) (W a) (W' a) := by
  simp only [dependentRegisterTrace]
  convert ptrace_prod_aux R M W W'

lemma ptrace_lin {S α : Type} [Fintype S] [Fintype α] {H : S → Type} [∀ i, Fintype (H i)]
    (R : Finset S) (c : α → α → ℂ) (N : α → α → Matrix (RegisterConfig H) (RegisterConfig H) ℂ)
    (w w' : Keep H R) :
    dependentRegisterTrace R (fun y z => ∑ x, ∑ x', c x x' * N x x' y z) w w' =
      ∑ x, ∑ x', c x x' * dependentRegisterTrace R (N x x') w w' := by
  simp only [dependentRegisterTrace, Finset.mul_sum]
  rw [sum4]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

lemma ptrace_tensor {A H I : Type} [Fintype A] [Fintype H] [Fintype I] {n : ℕ}
    (R : Finset (Fin n)) (E0 : Superop I (Fin n → H)) (ρ : Matrix (A → I) (A → I) ℂ)
    (W W' : A → {i // i ∈ R} → H) :
    dependentRegisterTrace (H := fun _ : Fin n => A → H) R (tensorEncoding (A := A) E0 ρ)
      (fun i a => W a i) (fun i a => W' a i) =
    tensG (fun X => dependentRegisterTrace (H := fun _ : Fin n => H) R (E0 X)) ρ W W' := by
  refine (ptrace_lin (H := fun _ : Fin n => A → H) R ρ
    (fun x x' y z => ∏ a, E0 (Matrix.single (x a) (x' a) 1) (fun i => y i a) (fun i => z i a))
    (fun i a => W a i) (fun i a => W' a i)).trans ?_
  simp only [tensG]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  congr 1
  exact ptrace_prod R (fun a => E0 (Matrix.single (x a) (x' a) 1)) W W'

section polar
variable {P : Type} [Fintype P]

lemma lin_add (L : Superop P P)
    (hlin : ∀ M q q', L M q q' = ∑ p, ∑ p', M p p' * L (Matrix.single p p' 1) q q')
    (M N : Matrix P P ℂ) : L (M + N) = L M + L N := by
  ext q q'
  rw [Matrix.add_apply, hlin (M + N), hlin M, hlin N]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma lin_smul (L : Superop P P)
    (hlin : ∀ M q q', L M q q' = ∑ p, ∑ p', M p p' * L (Matrix.single p p' 1) q q')
    (c : ℂ) (M : Matrix P P ℂ) : L (c • M) = c • L M := by
  ext q q'
  rw [Matrix.smul_apply, hlin (c • M), hlin M]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma fix_vec (L : Superop P P)
    (hlin : ∀ M q q', L M q q' = ∑ p, ∑ p', M p p' * L (Matrix.single p p' 1) q q')
    (hfix : ∀ ρ, IsDensityMatrix ρ → L ρ = ρ) (v : P → ℂ) (t : ℝ) (ht : 0 < t)
    (htr : (Matrix.vecMulVec v (star v)).trace = t) :
    L (Matrix.vecMulVec v (star v)) = Matrix.vecMulVec v (star v) := by
  have hd : IsDensityMatrix (t⁻¹ • Matrix.vecMulVec v (star v)) := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul (inv_nonneg.2 ht.le), ?_⟩
    rw [Matrix.trace_smul, htr]
    rw [Complex.real_smul]
    push_cast
    field_simp
  have h := hfix _ hd
  have e1 : (t⁻¹ • Matrix.vecMulVec v (star v)) = ((t⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
    ext; simp [Complex.real_smul]
  rw [e1, lin_smul L hlin] at h
  have ht0 : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := by simp [ht.ne']
  exact smul_right_injective _ ht0 h

lemma fix_single (L : Superop P P)
    (hlin : ∀ M q q', L M q q' = ∑ p, ∑ p', M p p' * L (Matrix.single p p' 1) q q')
    (hfix : ∀ ρ, IsDensityMatrix ρ → L ρ = ρ) (u u' : P) :
    L (Matrix.single u u' 1) = Matrix.single u u' 1 := by
  have h0 : ∀ w : P, L (Matrix.vecMulVec (Pi.single w 1) (star (Pi.single w 1))) =
      Matrix.vecMulVec (Pi.single w 1) (star (Pi.single w 1)) := by
    intro w
    apply fix_vec L hlin hfix _ 1 one_pos
    simp [Matrix.trace, Matrix.vecMulVec_apply, Pi.single_apply]
  have hs : ∀ w : P, Matrix.vecMulVec (Pi.single w (1:ℂ)) (star (Pi.single w 1)) = Matrix.single w w 1 := by
    intro w; ext p q
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
    by_cases hp : p = w <;> by_cases hq : q = w <;> simp_all [@eq_comm _ w]
  by_cases huu : u = u'
  · subst huu; rw [← hs]; exact h0 u
  have huu' : u' ≠ u := Ne.symm huu
  let v1 : P → ℂ := Pi.single u 1 + Pi.single u' 1
  let v2 : P → ℂ := Pi.single u 1 + Pi.single u' Complex.I
  have h1 : L (Matrix.vecMulVec v1 (star v1)) = Matrix.vecMulVec v1 (star v1) := by
    apply fix_vec L hlin hfix _ 2 two_pos
    rw [Matrix.trace, Fintype.sum_eq_add u u' huu]
    · simp [v1, Matrix.vecMulVec_apply, Pi.single_apply, huu, Ne.symm huu]
      norm_num
    · intro x hx
      simp [v1, Matrix.vecMulVec_apply, Pi.single_apply, hx.1, hx.2]
  have h2 : L (Matrix.vecMulVec v2 (star v2)) = Matrix.vecMulVec v2 (star v2) := by
    apply fix_vec L hlin hfix _ 2 two_pos
    rw [Matrix.trace, Fintype.sum_eq_add u u' huu]
    · simp [v2, Matrix.vecMulVec_apply, Pi.single_apply, huu, Ne.symm huu]
      norm_num
    · intro x hx
      simp [v2, Matrix.vecMulVec_apply, Pi.single_apply, hx.1, hx.2]
  have key : Matrix.single u u' (1:ℂ) = ((1:ℂ)/2) • Matrix.vecMulVec v1 (star v1) +
      (Complex.I/2) • Matrix.vecMulVec v2 (star v2) +
      (-(1 + Complex.I)/2) • (Matrix.vecMulVec (Pi.single u 1) (star (Pi.single u 1)) +
        Matrix.vecMulVec (Pi.single u' 1) (star (Pi.single u' 1))) := by
    rw [hs, hs]
    ext p q
    simp only [v1, v2, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply]
    by_cases hp : p = u <;> by_cases hq : q = u <;> by_cases hp' : p = u' <;> by_cases hq' : q = u' <;>
      simp_all [@eq_comm _ u p, @eq_comm _ u' p, @eq_comm _ u q, @eq_comm _ u' q] <;>
      ring_nf <;> simp [Complex.ext_iff] <;> norm_num
  rw [key, lin_add L hlin, lin_add L hlin, lin_smul L hlin, lin_smul L hlin, lin_smul L hlin,
    lin_add L hlin, h1, h2, h0, h0]

end polar

lemma comp_lin {P Q S : Type} [Fintype P] [Fintype Q] [Fintype S]
    (Φ : Superop Q S) (Ψ : Superop P Q)
    (hΦ : ∀ M q q', Φ M q q' = ∑ p, ∑ p', M p p' * Φ (Matrix.single p p' 1) q q')
    (hΨ : ∀ M q q', Ψ M q q' = ∑ p, ∑ p', M p p' * Ψ (Matrix.single p p' 1) q q')
    (M : Matrix P P ℂ) (s s' : S) :
    Φ (Ψ M) s s' = ∑ p, ∑ p', M p p' * Φ (Ψ (Matrix.single p p' 1)) s s' := by
  rw [hΦ (Ψ M)]
  simp only [hΨ M, Finset.sum_mul]
  simp only [hΦ (Ψ (Matrix.single _ _ 1)), Finset.mul_sum]
  rw [sum4]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

lemma isChannel_inst {ι κ : Type} (i1 i2 : DecidableEq ι) (f1 f2 : Fintype ι) (g1 g2 : Fintype κ)
    (Φ : Superop ι κ) (h : @IsChannel ι κ f1 g1 i1 Φ) : @IsChannel ι κ f2 g2 i2 Φ := by
  obtain rfl := Subsingleton.elim i1 i2
  obtain rfl := Subsingleton.elim f1 f2
  obtain rfl := Subsingleton.elim g1 g2
  exact h

lemma correct_core {A I H : Type} [Fintype A] [Fintype I] [Fintype H] {n : ℕ}
    (E0 : Superop I (Fin n → H)) (hE0 : IsChannel E0) (R : Finset (Fin n))
    (D0 : Superop (Keep (fun _ : Fin n => H) R) I) (hD0c : IsChannel D0)
    (hD0 : ∀ ρ, IsDensityMatrix ρ → D0 (dependentRegisterTrace R (E0 ρ)) = ρ) :
    ∃ D : Superop (Keep (fun _ : Fin n => A → H) R) (A → I),
      IsChannel D ∧ ∀ ρ, IsDensityMatrix ρ →
        D (dependentRegisterTrace R (tensorEncoding (A := A) E0 ρ)) = ρ := by
  let e' : (A → Keep (fun _ : Fin n => H) (R)) ≃
      Keep (fun _ : Fin n => A → H) (R) :=
    Equiv.piComm (fun (_ : A) (_ : {i // i ∈ R}) => H)
  refine ⟨fun Y => tensG (A := A) D0 (Y.submatrix ⇑e' ⇑e'),
    isChannel_inst _ _ _ _ _ _ _ (channel_reindex_in _
      (isChannel_inst _ _ _ _ _ _ _ (tensG_channel D0 (isChannel_inst _ _ _ _ _ _ _ hD0c))) e'), ?_⟩
  intro ρ hρ
  have hsub : (dependentRegisterTrace (H := fun _ : Fin n => A → H) (R)
      (tensorEncoding (A := A) E0 ρ)).submatrix ⇑e' ⇑e' =
      tensG (fun X => dependentRegisterTrace (H := fun _ : Fin n => H) (R) (E0 X)) ρ := by
    ext W W'
    exact ptrace_tensor (R) E0 ρ W W'
  show tensG (A := A) D0 ((dependentRegisterTrace (H := fun _ : Fin n => A → H) (R)
      (tensorEncoding (A := A) E0 ρ)).submatrix ⇑e' ⇑e') = ρ
  rw [hsub, tensG_comp D0 _ (chan_lin D0 (isChannel_inst _ _ _ _ _ _ _ hD0c))]
  apply tensG_id
  intro u u'
  have hΨ : ∀ (M : Matrix I I ℂ) q q',
      dependentRegisterTrace (H := fun _ : Fin n => H) (R) (E0 M) q q' =
      ∑ p, ∑ p', M p p' * dependentRegisterTrace (H := fun _ : Fin n => H) (R)
        (E0 (Matrix.single p p' 1)) q q' := by
    intro M q q'
    have hE : E0 M = fun y z => ∑ p, ∑ p', M p p' * E0 (Matrix.single p p' 1) y z := by
      funext y z; exact chan_lin E0 (isChannel_inst _ _ _ _ _ _ _ hE0) M y z
    rw [hE]
    exact ptrace_lin (H := fun _ : Fin n => H) _ M (fun p p' => E0 (Matrix.single p p' 1)) q q'
  exact fix_single (fun M => D0 (dependentRegisterTrace (H := fun _ : Fin n => H) (R) (E0 M)))
    (comp_lin D0 _ (chan_lin D0 (isChannel_inst _ _ _ _ _ _ _ hD0c)) hΨ) hD0 u u'

theorem solution
    {G A I H : Type} [Group G] [Fintype G] [Fintype A] [MulAction G A]
    [Fintype I] [Nonempty I] [Fintype H] [Nonempty H]
    {n k : ℕ} (hkn : k ≤ n)
    (E0 : Superop I (Fin n → H)) (hE0 : IsChannel E0)
    (hcorrect : CorrectsErasedSubsets (H := fun _ : Fin n => H) k E0) :
    IsChannel (tensorEncoding (A := A) E0) ∧
    ErasureCovariant (H := fun _ : Fin n => A → H)
      (fun g : G => copyPermutation (A := A) (I := I) g)
      (fun (g : G) (_ : Fin n) => copyPermutation (A := A) (I := H) g) (tensorEncoding (A := A) E0) ∧
    CorrectsErasedSubsets (H := fun _ : Fin n => A → H) k (tensorEncoding (A := A) E0) := by
  refine ⟨?_, perm_covariant E0, ?_⟩
  · exact isChannel_inst _ _ _ _ _ _ _ (channel_reindex_out (tensG (A := A) E0)
      (isChannel_inst _ _ _ _ _ _ _ (tensG_channel E0 (isChannel_inst _ _ _ _ _ _ _ hE0)))
      (Equiv.piComm (fun (_ : Fin n) (_ : A) => H)))
  · intro J hJ
    obtain ⟨D0, hD0c, hD0⟩ := hcorrect J hJ
    obtain ⟨D, hDc, hD⟩ := correct_core (A := A) E0 (isChannel_inst _ _ _ _ _ _ _ hE0) _ D0
      (isChannel_inst _ _ _ _ _ _ _ hD0c) (fun ρ hρ => hD0 ρ hρ)
    refine ⟨D, isChannel_inst _ _ _ _ _ _ _ hDc, fun ρ hρ => ?_⟩
    exact hD ρ hρ
