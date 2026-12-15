-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P18.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:43:31.022621+00:00
-- url     : https://prove2.me/submissions/56eb800b-d009-40cb-90d5-4fb10f3f147d

import Definitions.hex_f4.hex_10.Def_QAlgorithms_Papers_Independent_Advance50_P18

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18
open scoped ComplexConjugate

section
variable {K Q A : Type*} [Fintype K] [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

noncomputable def Lam (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix (Q × A) (Q × A) ℂ where
  toFun X := encrypt E (Matrix.kronecker X anc)
  map_add' X Y := by
    simp only [Matrix.kronecker, Matrix.add_kronecker, encrypt, Matrix.mul_add, Matrix.add_mul,
      smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.kronecker, Matrix.smul_kronecker, encrypt, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _

lemma Lam_apply (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ) (X : Matrix Q Q ℂ) :
    Lam E anc X = encrypt E (Matrix.kronecker X anc) := rfl

lemma pd_ket (y : Q) : pureDensity (ket y) = Matrix.single y y (1 : ℂ) := by
  ext a b
  simp [pureDensity, ket, Matrix.single_apply, EuclideanSpace.single_apply]
  by_cases h1 : a = y <;> by_cases h2 : b = y <;> simp_all [eq_comm]

lemma Lam_single (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ)
    (rho0 : Matrix (Q × A) (Q × A) ℂ)
    (h : ∀ ψ : EuclideanSpace ℂ Q, IsState ψ → encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0)
    (y z : Q) : Lam E anc (Matrix.single y z 1) = if y = z then rho0 else 0 := by
  by_cases hyz : y = z
  · subst hyz
    rw [if_pos rfl, ← pd_ket, Lam_apply]
    apply h
    simp [IsState, ket]
  rw [if_neg hyz]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hc2 : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hcr : conj c = c := Complex.conj_ofReal _
  -- two test vectors
  let ψ : ℂ → EuclideanSpace ℂ Q := fun t => WithLp.toLp 2 (fun w =>
    c * ((if w = y then 1 else 0) + t * (if w = z then 1 else 0)))
  have hstate : ∀ t : ℂ, ‖t‖ = 1 → IsState (ψ t) := by
    intro t ht
    unfold IsState
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    rw [Fintype.sum_eq_add y z hyz]
    · simp only [ψ, if_pos rfl, if_neg hyz, if_neg (Ne.symm hyz)]
      simp only [mul_zero, add_zero, zero_add, mul_one, norm_mul, ht, hc]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
      simp only [if_true, norm_one, mul_one, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      norm_num
    · intro w ⟨h1, h2⟩
      simp [ψ, h1, h2]
  have hpd : ∀ t : ℂ, ‖t‖ = 1 → pureDensity (ψ t) = (1/2 : ℂ) • (Matrix.single y y 1 + Matrix.single z z 1
      + conj t • Matrix.single y z 1 + t • Matrix.single z y 1) := by
    intro t ht
    have hzy : z ≠ y := Ne.symm hyz
    have htt : t * conj t = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; simp
    ext a b
    simp only [pureDensity, ψ, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, map_mul, map_add, hcr, smul_eq_mul]
    have tri : ∀ w : Q, w = y ∨ w = z ∨ (w ≠ y ∧ w ≠ z ∧ y ≠ w ∧ z ≠ w) := by
      intro w
      by_cases h1 : w = y
      · exact Or.inl h1
      by_cases h2 : w = z
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h1, h2, Ne.symm h1, Ne.symm h2⟩)
    rcases tri a with rfl | rfl | ⟨a1, a2, a3, a4⟩ <;>
    rcases tri b with rfl | rfl | ⟨b1, b2, b3, b4⟩ <;>
      simp_all
    all_goals first
      | linear_combination (t * starRingEnd ℂ t - 2) * hc2 + (1/2 : ℂ) * htt
      | linear_combination (t * starRingEnd ℂ t) * hc2 + (1/2 : ℂ) * htt
      | linear_combination (starRingEnd ℂ t) * hc2
      | linear_combination t * hc2
      | linear_combination hc2
      | linear_combination (2:ℂ) * hc2
  have hdiag : ∀ w : Q, Lam E anc (Matrix.single w w 1) = rho0 := by
    intro w; rw [← pd_ket, Lam_apply]; apply h; simp [IsState, ket]
  have e1 := h (ψ 1) (hstate 1 (by simp))
  have e2 := h (ψ Complex.I) (hstate Complex.I (by simp))
  rw [hpd 1 (by simp), ← Lam_apply] at e1
  rw [hpd Complex.I (by simp), ← Lam_apply] at e2
  simp only [map_smul, map_add, hdiag] at e1 e2
  ext i l
  have f1 := congrFun (congrFun e1 i) l
  have f2 := congrFun (congrFun e2 i) l
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I,
    Matrix.zero_apply] at f1 f2 ⊢
  linear_combination f1 + Complex.I * f2 + (Lam E anc (Matrix.single y z 1) i l / 2 -
    Lam E anc (Matrix.single z y 1) i l / 2) * Complex.I_sq

lemma Lam_rank1 (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ)
    (rho0 : Matrix (Q × A) (Q × A) ℂ)
    (h : ∀ ψ : EuclideanSpace ℂ Q, IsState ψ → encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0)
    (u v : Q → ℂ) :
    Lam E anc (Matrix.of fun a b => u a * conj (v b)) = (∑ y, u y * conj (v y)) • rho0 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun a b => u a * conj (v b))]
  have hs : ∀ y z : Q, Matrix.single y z ((Matrix.of fun a b => u a * conj (v b)) y z)
      = (u y * conj (v z)) • Matrix.single y z (1 : ℂ) := by
    intro y z; rw [Matrix.smul_single, smul_eq_mul, mul_one]; rfl
  simp only [hs, map_sum, map_smul, Lam_single E anc rho0 h, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_smul]
end

section constr
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

lemma star_ite' (c : Prop) [Decidable c] (a : ℂ) :
    star (if c then a else 0) = if c then star a else 0 := by
  split_ifs <;> simp

noncomputable def Gk (U : Matrix (Q × A) (Q × A) ℂ) : Matrix ((Q × Q) × A) ((Q × Q) × A) ℂ :=
  fun i j => if i.1.1 = j.1.1 then U (i.1.2, i.2) (j.1.2, j.2) else 0

lemma Gk_conj_apply (U : Matrix (Q × A) (Q × A) ℂ) (Z : Matrix ((Q × Q) × A) ((Q × Q) × A) ℂ)
    (i l : (Q × Q) × A) :
    (Gk U * Z * (Gk U).conjTranspose) i l =
      (U * (Matrix.of fun (p q : Q × A) => Z ((i.1.1, p.1), p.2) ((l.1.1, q.1), q.2)) *
        U.conjTranspose)
        (i.1.2, i.2) (l.1.2, l.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Gk, Fintype.sum_prod_type, Matrix.of_apply]
  simp only [ite_mul, zero_mul, star_ite', star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma Gk_unitary (U : Matrix (Q × A) (Q × A) ℂ) (hU : U ∈ Matrix.unitaryGroup (Q × A) ℂ) :
    Gk U ∈ Matrix.unitaryGroup ((Q × Q) × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  ext i l
  have e := congrFun (congrFun hU' (i.1.2, i.2)) (l.1.2, l.2)
  simp only [Matrix.mul_apply, Matrix.star_apply, Gk, Fintype.sum_prod_type] at e ⊢
  simp only [star_ite', ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [e]
  obtain ⟨⟨r, s⟩, b⟩ := i
  obtain ⟨⟨r', s'⟩, b'⟩ := l
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
end constr

section bell
variable {n : ℕ}

lemma psum {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → R) :
    ∏ j, ∑ b, f j b = ∑ x : Fin n → Bool, ∏ j, f j (x j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

noncomputable def chi (x r : Qubits n) : ℂ := ∏ j, if (x j && r j) then -1 else 1
def xorb (r x : Qubits n) : Qubits n := fun j => xor (r j) (x j)
noncomputable def cn (n : ℕ) : ℂ := (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)

noncomputable def Bm (n : ℕ) : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
  fun rs x => cn n * chi x.1 rs.1 * (if rs.2 = xorb rs.1 x.2 then 1 else 0)

lemma chi_conj (x r : Qubits n) : conj (chi x r) = chi x r := by
  simp only [chi, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma chi_sq (x r : Qubits n) : chi x r * chi x r = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

lemma char_sum (x x' : Qubits n) :
    ∑ r, chi x r * chi x' r = if x = x' then (2 : ℂ) ^ n else 0 := by
  simp only [chi, ← Finset.prod_mul_distrib]
  rw [← psum (fun j b => (if (x j && b) then (-1 : ℂ) else 1) * (if (x' j && b) then -1 else 1))]
  have : ∀ j, ∑ b : Bool, (if (x j && b) then (-1 : ℂ) else 1) * (if (x' j && b) then -1 else 1)
      = if x j = x' j then 2 else 0 := by
    intro j; cases x j <;> cases x' j <;> simp [Fintype.sum_bool] <;> norm_num
  simp only [this]
  rw [Finset.prod_ite_zero]
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (funext fun i => h' i (Finset.mem_univ i))

lemma cn_sq (n : ℕ) : cn n * cn n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [cn, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

lemma xorb_left (r a b : Qubits n) : xorb r a = xorb r b ↔ a = b := by
  constructor
  · intro h; funext j; have := congrFun h j; simp [xorb] at this; exact this
  · rintro rfl; rfl

lemma xorb_right (r r' a : Qubits n) : xorb r a = xorb r' a ↔ r = r' := by
  constructor
  · intro h; funext j; have := congrFun h j; simp [xorb] at this; exact this
  · rintro rfl; rfl

lemma hs2 (a b : ℂ) (u v : Qubits n) :
    ∑ s, (a * if s = u then 1 else 0) * (b * if s = v then 1 else 0) = if u = v then a * b else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp [eq_comm]

lemma cn_conj (n : ℕ) : conj (cn n) = cn n := Complex.conj_ofReal _
lemma cn_star (n : ℕ) : star (cn n) = cn n := Complex.conj_ofReal _
lemma chi_star (x r : Qubits n) : star (chi x r) = chi x r := chi_conj x r

lemma Bm_unitary (n : ℕ) : Bm n ∈ Matrix.unitaryGroup (Qubits n × Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  simp only [Matrix.mul_apply, Matrix.star_apply, Bm, Fintype.sum_prod_type, star_mul', star_ite',
    star_one, hs2, xorb_left, cn_star, chi_star]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨x1', x2'⟩ := x'
  by_cases h2 : x2 = x2'
  · subst h2
    simp only [if_true]
    have : ∀ r, cn n * chi x1 r * (cn n * chi x1' r) = (cn n * cn n) * (chi x1 r * chi x1' r) := by
      intro r; ring
    simp only [this, ← Finset.mul_sum, char_sum, cn_sq, Matrix.one_apply, Prod.mk.injEq, and_true]
    split_ifs <;> simp
  · simp only [h2, if_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, and_false]

lemma Bm_inner (x : Qubits n × Qubits n) (r r' : Qubits n) :
    ∑ s, Bm n (r, s) x * conj (Bm n (r', s) x) = if r = r' then ((2 : ℂ) ^ n)⁻¹ else 0 := by
  simp only [Bm, map_mul, apply_ite (starRingEnd ℂ), map_one, map_zero, chi_conj, cn_conj, hs2,
    xorb_right]
  split_ifs with h
  · subst h
    rw [← cn_sq]
    linear_combination (cn n * cn n) * chi_sq x.1 r
  · rfl
end bell

open scoped ComplexOrder in
lemma smi_density (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    IsDensityMatrix (sourceMixedIdentity I) := by
  refine ⟨?_, ?_⟩
  · unfold sourceMixedIdentity
    apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    have : ((Fintype.card I : ℂ)⁻¹) = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  · unfold sourceMixedIdentity
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

lemma kron_unitary2 {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (V : Matrix X X ℂ) (W : Matrix A A ℂ) (hV : V ∈ Matrix.unitaryGroup X ℂ)
    (hW : W ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.kronecker V W ∈ Matrix.unitaryGroup (X × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hW' := Matrix.mem_unitaryGroup_iff'.mp hW
  have hV' := Matrix.mem_unitaryGroup_iff'.mp hV
  simp only [Matrix.kronecker, Matrix.star_eq_conjTranspose] at hW' hV' ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV', hW', Matrix.one_kronecker_one]

open scoped ComplexOrder in
lemma redOut_density {n a : ℕ} (rho0 : Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)
    (h : IsDensityMatrix rho0) : IsDensityMatrix (reductionOutput rho0) := by
  have hs := smi_density (Qubits n)
  refine ⟨?_, ?_⟩
  · have e : reductionOutput rho0 = (Matrix.kroneckerMap (· * ·) (sourceMixedIdentity (Qubits n)) rho0).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      ext ⟨⟨r, s⟩, b⟩ ⟨⟨r', s'⟩, b'⟩; rfl
    rw [e]
    exact (hs.1.kronecker h.1).submatrix _
  · have t1 := hs.2
    have t2 := h.2
    simp only [Matrix.trace, Matrix.diag, reductionOutput, Fintype.sum_prod_type] at t1 t2 ⊢
    simp only [← Finset.mul_sum, t1, t2, mul_one, one_mul]

theorem thm52 (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (allPure (Qubits n)) E anc rho0) :
    ∃ Eprime : KeyedUnitaryEnsemble (Fin N) ((Qubits n × Qubits n) × Qubits a),
      Eprime.p = E.p ∧
      PQC (classicalSource (Qubits n × Qubits n)) Eprime anc (reductionOutput rho0) := by
  obtain ⟨⟨hp0, hp1, hU⟩, hanc, hrho, hS⟩ := h
  have hpure : ∀ ψ : EuclideanSpace ℂ (Qubits n), IsState ψ →
      encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0 := fun ψ hψ => (hS ψ hψ).2
  refine ⟨⟨E.p, fun k => Gk (E.U k) * Matrix.kronecker (Bm n) 1⟩, rfl,
    ⟨hp0, hp1, fun k => Submonoid.mul_mem _ (Gk_unitary _ (hU k))
      (kron_unitary2 _ _ (Bm_unitary n) (Submonoid.one_mem _))⟩, hanc, redOut_density rho0 hrho, ?_⟩
  rintro psi ⟨x, rfl⟩
  refine ⟨by simp [IsState, ket], ?_⟩
  have hB : Matrix.kronecker (Bm n) 1 * Matrix.kronecker (pureDensity (ket x)) anc *
      (Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ)).conjTranspose =
      Matrix.kronecker (Matrix.of fun p q => Bm n p x * conj (Bm n q x)) anc := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, mul_one]
    congr 1
    ext p q
    simp [Matrix.mul_apply, pureDensity, ket, EuclideanSpace.single_apply, Matrix.conjTranspose_apply]
  ext i l
  simp only [encrypt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have e1 : ∀ k, (Gk (E.U k) * Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ) *
      Matrix.kronecker (pureDensity (ket x)) anc *
      (Gk (E.U k) * Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ)).conjTranspose) i l =
      (E.U k * Matrix.kronecker (Matrix.of fun s s' => Bm n (i.1.1, s) x * conj (Bm n (l.1.1, s') x)) anc
        * (E.U k).conjTranspose) (i.1.2, i.2) (l.1.2, l.2) := by
    intro k
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (Gk _), Matrix.mul_assoc (Gk _), ← Matrix.mul_assoc _ _ (Gk _).conjTranspose,
      hB, ← Matrix.mul_assoc, Gk_conj_apply]
    rfl
  simp only [e1]
  have e2 := congrFun (congrFun (Lam_rank1 E anc rho0 hpure (fun s => Bm n (i.1.1, s) x)
    (fun s => Bm n (l.1.1, s) x)) (i.1.2, i.2)) (l.1.2, l.2)
  rw [Lam_apply] at e2
  simp only [encrypt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e2
  rw [e2, Bm_inner]
  simp only [reductionOutput, sourceMixedIdentity, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> push_cast <;> ring

theorem solution (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (allPure (Qubits n)) E anc rho0) :
    ∃ Eprime : KeyedUnitaryEnsemble (Fin N) ((Qubits n × Qubits n) × Qubits a),
      Eprime.p = E.p ∧
      PQC (classicalSource (Qubits n × Qubits n)) Eprime anc (reductionOutput rho0) :=
  thm52 n a N E anc rho0 h
