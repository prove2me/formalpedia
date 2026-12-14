-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:26:46.550725+00:00
-- url     : https://prove2.me/submissions/cd9cf805-bc68-4bbd-b268-39b24aa54c77

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

open AdvFTQC.Codes

namespace P2M_d99b6429

open MvPolynomial

section basic

variable {F : Type*} [Field F]

lemma hadamardMul_apply {P : Type*} (β : P → F) (y : P → F) (p : P) :
    hadamardMul β y p = β p * y p := rfl

lemma evalAt_apply {ι P : Type*} (pt : P → ι → F) (f : MvPolynomial ι F) (p : P) :
    evalAt F pt f p = MvPolynomial.eval (pt p) f := rfl

lemma evalOn1_apply (E : Finset F) (f : Polynomial F) (x : E) :
    evalOn1 F E f x = f.eval (x : F) := rfl

lemma tensorVec_apply {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (c : ∀ i, Nᵢ i → F)
    (x : ∀ i, Nᵢ i) : tensorVec c x = ∏ i, c i (x i) := rfl

lemma polySpace1_Ico_eq (ℓ : ℕ) :
    polySpace1 F (Set.Ico (0 : ℝ) ℓ) = Polynomial.degreeLT F ℓ := by
  classical
  rw [Polynomial.degreeLT_eq_span_X_pow, polySpace1, Finset.coe_image]
  congr 2
  ext e
  simp [Set.mem_Ico]

lemma box_eq {ι : Type*} (ℓ : ι → ℕ) :
    polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (ℓ i)) =
      restrictSupport F {e : ι →₀ ℕ | ∀ i, e i < ℓ i} := by
  unfold polySpace
  congr 1
  ext e
  simp [Set.mem_pi, Set.mem_Ico]

lemma eval_monomial_one {ι : Type*} [Fintype ι] (k : ι →₀ ℕ) (x : ι → F) :
    eval x (monomial k (1 : F)) = ∏ i, x i ^ k i := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype]
  intro i
  simp

/-- Dot product with a fixed vector, as a linear map. -/
def dotL {N : Type*} [Fintype N] (w : N → F) : (N → F) →ₗ[F] F where
  toFun v := v ⬝ᵥ w
  map_add' a b := add_dotProduct a b w
  map_smul' r a := by simp [smul_dotProduct]

lemma dotL_apply {N : Type*} [Fintype N] (w v : N → F) : dotL w v = v ⬝ᵥ w := rfl

/-- The per-factor functional `g ↦ ∑_e c(e) β(e) g(e)`. -/
noncomputable def phi (s : Finset F) (β : s → F) (c : s → F) : Polynomial F →ₗ[F] F :=
  dotL c ∘ₗ hadamardMul β ∘ₗ evalOn1 F s

lemma phi_apply (s : Finset F) (β : s → F) (c : s → F) (g : Polynomial F) :
    phi s β c g = ∑ e : s, c e * (β e * g.eval (e : F)) := by
  simp only [phi, LinearMap.comp_apply, dotL_apply, dotProduct, hadamardMul_apply,
    evalOn1_apply]
  exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)

/-- Lagrange: a polynomial of degree `< |s|` is determined by its values on `s`. -/
lemma eval_eq_sum_basis [DecidableEq F] (s : Finset F) (g : Polynomial F)
    (hg : g.degree < s.card) (t : F) :
    g.eval t = ∑ e : s, (Lagrange.basis s id (e : F)).eval t * g.eval (e : F) := by
  conv_lhs => rw [Lagrange.eq_interpolate (v := id) (s := s) (Set.injOn_id _) hg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [mul_comm]

/-- With weights `c(e) = L_e(t)/β(e)`, the functional `phi` is evaluation at `t`
on polynomials of degree `< |s|`. -/
lemma phi_lagrange [DecidableEq F] (s : Finset F) (β : s → F) (hβ : ∀ e, β e ≠ 0) (t : F)
    (g : Polynomial F) (hg : g.degree < s.card) :
    phi s β (fun e => (Lagrange.basis s id (e : F)).eval t / β e) g = g.eval t := by
  rw [phi_apply, eval_eq_sum_basis s g hg t]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have := hβ e
  field_simp

/-- A functional vanishing on the polynomials of degree `< ℓ` that vanish on `A` (`|A| ≤ ℓ`)
is, on polynomials of degree `< ℓ`, a combination of evaluations at the points of `A`. -/
lemma phi_eq_sum_A [DecidableEq F] (A : Finset F) (ℓ : ℕ) (hA : A.card ≤ ℓ)
    (φ : Polynomial F →ₗ[F] F)
    (hφ : ∀ g : Polynomial F, g.degree < ℓ → (∀ a ∈ A, g.eval a = 0) → φ g = 0)
    (g : Polynomial F) (hg : g.degree < ℓ) :
    φ g = ∑ a ∈ A, φ (Lagrange.basis A id a) * g.eval a := by
  set r := Lagrange.interpolate A id (fun a => g.eval a) with hr
  have hr_deg : r.degree < A.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have h1 : φ (g - r) = 0 := by
    apply hφ
    · calc (g - r).degree ≤ max g.degree r.degree := Polynomial.degree_sub_le _ _
        _ < ℓ := max_lt hg (lt_of_lt_of_le hr_deg (by exact_mod_cast hA))
    · intro a ha
      rw [Polynomial.eval_sub, hr]
      have := Lagrange.eval_interpolate_at_node (fun a => g.eval a) (Set.injOn_id (A : Set F)) ha
      simp only [id] at this
      rw [this, sub_self]
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, hr, Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

lemma eq_on_box {u : ℕ} (ℓ : Fin u → ℕ) (Φ Ψ : MvPolynomial (Fin u) F →ₗ[F] F)
    (h : ∀ k : Fin u →₀ ℕ, (∀ i, k i < ℓ i) → Φ (monomial k 1) = Ψ (monomial k 1))
    (f : MvPolynomial (Fin u) F)
    (hf : f ∈ restrictSupport F {e : Fin u →₀ ℕ | ∀ i, e i < ℓ i}) :
    Φ f = Ψ f := by
  rw [restrictSupport_eq_span] at hf
  refine LinearMap.eqOn_span' ?_ hf
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

lemma eval_monomial_equiv {u : ℕ} (k : Fin u → ℕ) (a : F) (x : Fin u → F) :
    eval x (monomial (Finsupp.equivFunOnFinite.symm k) a) = a * ∏ i, x i ^ k i := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i
    simp

end basic

section code

variable {F : Type*} [Field F] [Fintype F] {u : ℕ} (D : PolyEvalData F (Fin u))

lemma tensorWeight_apply (x : ∀ i, D.E i) : D.tensorWeight x = ∏ i, D.β i (x i) := rfl

lemma point_apply (x : ∀ i, D.E i) (i : Fin u) : D.point x i = (x i : F) := rfl

/-- The functional `f ↦ (β ∗ ev(f)) · (⊗ cᵢ)`. -/
noncomputable def bigPhi (c : ∀ i, D.E i → F) : MvPolynomial (Fin u) F →ₗ[F] F :=
  dotL (tensorVec c) ∘ₗ hadamardMul D.tensorWeight ∘ₗ evalAt F D.point

lemma bigPhi_apply (c : ∀ i, D.E i → F) (f : MvPolynomial (Fin u) F) :
    bigPhi D c f = (hadamardMul D.tensorWeight (evalAt F D.point f)) ⬝ᵥ tensorVec c := rfl

lemma bigPhi_monomial (c : ∀ i, D.E i → F) (k : Fin u →₀ ℕ) :
    bigPhi D c (monomial k 1) = ∏ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) := by
  rw [bigPhi_apply]
  simp only [phi_apply, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Fintype.prod_sum]
  simp only [dotProduct, hadamardMul_apply, evalAt_apply, eval_monomial_one, tensorVec_apply,
    tensorWeight_apply, point_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  ring

lemma natDegree_lt_of_mem {ℓ : ℕ} (hℓ : 0 < ℓ) {g : Polynomial F}
    (hg : g ∈ polySpace1 F (Set.Ico (0 : ℝ) ℓ)) : g.natDegree < ℓ := by
  rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT] at hg
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hℓ
  · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg

lemma CZ_eq (hD : D.WellDefined) :
    D.code.CZ = weightCode D.tensorWeight
      ((polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i))).map (evalAt F D.point)) := by
  classical
  apply le_antisymm
  · show tensorCode (fun i => D.factorZ i) ≤ _
    unfold tensorCode
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    have hc' : ∀ i, ∃ g : Polynomial F, g.natDegree < D.ℓ i ∧
        c i = hadamardMul (D.β i) (evalOn1 F (D.E i) g) := by
      intro i
      have h1 := hc i
      unfold PolyEvalData.factorZ weightCode at h1
      obtain ⟨y, hy, hyc⟩ := Submodule.mem_map.mp h1
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨g, natDegree_lt_of_mem (hD i).1 hg, hyc.symm⟩
    choose g hg hcg using hc'
    let G : MvPolynomial (Fin u) F := ∑ k ∈ Fintype.piFinset (fun i => Finset.range (D.ℓ i)),
      monomial (Finsupp.equivFunOnFinite.symm k) (∏ i, (g i).coeff (k i))
    refine ⟨evalAt F D.point G, Submodule.mem_map_of_mem ?_, ?_⟩
    · rw [box_eq]
      refine Submodule.sum_mem _ (fun k hk => ?_)
      rw [mem_restrictSupport_iff]
      intro e he
      have he' := support_monomial_subset he
      rw [Finset.mem_singleton] at he'
      subst he'
      rw [Fintype.mem_piFinset] at hk
      intro i
      simpa using hk i
    · funext x
      rw [hadamardMul_apply, tensorWeight_apply, tensorVec_apply, evalAt_apply]
      simp only [hcg, hadamardMul_apply, evalOn1_apply]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [G, map_sum, eval_monomial_equiv, point_apply]
      simp only [fun i => Polynomial.eval_eq_sum_range' (hg i)]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.prod_mul_distrib]
  · unfold weightCode
    rw [box_eq, restrictSupport_eq_span, Submodule.map_span, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun i => hadamardMul (D.β i) (evalOn1 F (D.E i) (Polynomial.X ^ (k i))),
      fun i => ?_, ?_⟩
    · unfold PolyEvalData.factor PolyEvalData.factorZ weightCode
      refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
      rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact_mod_cast hk i
    · funext x
      simp only [hadamardMul_apply, evalAt_apply, eval_monomial_one, tensorVec_apply,
        tensorWeight_apply, point_apply, evalOn1_apply, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.prod_mul_distrib]

lemma aeval_monomial_one' (k : Fin u →₀ ℕ) (a : Fin u → F) :
    MvPolynomial.aeval a (monomial k (1 : F)) = ∏ i, a i ^ k i := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
  intro i
  simp

omit [Fintype F] in
lemma mem_dual_span {N : Type*} [Fintype N] (S : Set (N → F)) (y : N → F) :
    y ∈ dual (Submodule.span F S) ↔ ∀ w ∈ S, y ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw
    exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact h w hw
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]

lemma CZ_inf_dual_CX (hD : D.WellDefined) :
    D.code.CZ ⊓ dual D.code.CX = weightCode D.tensorWeight
      ((polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA).map
        (evalAt F D.point)) := by
  classical
  have hCZ := CZ_eq D hD
  have hCX : D.code.CX = Submodule.span F {v | ∃ c : ∀ i, D.E i → F,
      (∀ i, c i ∈ dual (D.factorXDual i)) ∧ v = tensorVec c} := rfl
  apply le_antisymm
  · rintro y ⟨hyZ, hyX⟩
    rw [hCZ] at hyZ
    unfold weightCode at hyZ
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hyZ
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    unfold weightCode
    refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
    unfold polySpaceVanishing
    refine Submodule.mem_inf.mpr ⟨hf, ?_⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    intro a ha
    rw [PolyEvalData.setA, Set.mem_univ_pi] at ha
    let c : ∀ i, D.E i → F := fun i e =>
      (Lagrange.basis (D.E i) id (e : F)).eval (a i) / D.β i e
    have hcX : tensorVec c ∈ D.code.CX := by
      rw [hCX]
      apply Submodule.subset_span
      refine ⟨c, fun i => ?_, rfl⟩
      intro b hb
      unfold PolyEvalData.factorXDual weightCode at hb
      obtain ⟨z', hz', rfl⟩ := Submodule.mem_map.mp hb
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hz'
      unfold polySpace1Vanishing at hg
      obtain ⟨hg1, hg2⟩ := Submodule.mem_inf.mp hg
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Polynomial.leval_apply] at hg2
      rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT] at hg1
      have hgE : g.degree < (D.E i).card :=
        lt_of_lt_of_le hg1 (by exact_mod_cast (hD i).2.2.2.1)
      have h3 := phi_lagrange (D.E i) (D.β i) (hD i).2.2.2.2 (a i) g hgE
      rw [dotProduct_comm]
      have h2 : hadamardMul (D.β i) (evalOn1 F (D.E i) g) ⬝ᵥ c i =
          phi (D.E i) (D.β i) (c i) g := rfl
      rw [h2]
      exact h3.trans (hg2 (a i) (ha i))
    have h0 : bigPhi D c f = 0 := hyX _ hcX
    have heq : bigPhi D c f = (MvPolynomial.aeval a).toLinearMap f := by
      rw [box_eq] at hf
      refine eq_on_box D.ℓ (bigPhi D c) (MvPolynomial.aeval a).toLinearMap ?_ f hf
      intro k hk
      rw [bigPhi_monomial]
      have h4 : ∀ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) = (a i) ^ (k i) := by
        intro i
        rw [phi_lagrange (D.E i) (D.β i) (hD i).2.2.2.2 (a i) _ ?_]
        · simp
        · rw [Polynomial.degree_X_pow]
          exact_mod_cast lt_of_lt_of_le (hk i) (hD i).2.2.2.1
      simp only [h4, AlgHom.toLinearMap_apply, aeval_monomial_one']
    rw [AlgHom.toLinearMap_apply] at heq
    rw [← heq]
    exact h0
  · intro y hy
    unfold weightCode at hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    unfold polySpaceVanishing at hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hf2
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [hCZ]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hf1)
    · rw [hCX, mem_dual_span]
      rintro _ ⟨c, hc, rfl⟩
      show bigPhi D c f = 0
      let lam : ∀ i, F → F := fun i t =>
        phi (D.E i) (D.β i) (c i) (Lagrange.basis (D.A i) id t)
      let Ψ : MvPolynomial (Fin u) F →ₗ[F] F :=
        ∑ a ∈ Fintype.piFinset (fun i => D.A i),
          (∏ i, lam i (a i)) • (MvPolynomial.aeval a).toLinearMap
      have hΨ : ∀ p, Ψ p = ∑ a ∈ Fintype.piFinset (fun i => D.A i),
          (∏ i, lam i (a i)) * MvPolynomial.aeval a p := by
        intro p
        simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          smul_eq_mul]
      have hφ : ∀ i (g : Polynomial F), g.degree < D.ℓ i → (∀ t ∈ D.A i, g.eval t = 0) →
          phi (D.E i) (D.β i) (c i) g = 0 := by
        intro i g hg hgA
        have hb : hadamardMul (D.β i) (evalOn1 F (D.E i) g) ∈ D.factorXDual i := by
          unfold PolyEvalData.factorXDual weightCode
          refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
          unfold polySpace1Vanishing
          refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT]
            exact hg
          · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Polynomial.leval_apply]
            intro t ht
            exact hgA t ht
        have h5 := hc i _ hb
        rw [dotProduct_comm] at h5
        exact h5
      have heq : bigPhi D c f = Ψ f := by
        rw [box_eq] at hf1
        refine eq_on_box D.ℓ (bigPhi D c) Ψ ?_ f hf1
        intro k hk
        rw [bigPhi_monomial, hΨ]
        have h6 : ∀ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) =
            ∑ t ∈ D.A i, lam i t * t ^ (k i) := by
          intro i
          rw [phi_eq_sum_A (D.A i) (D.ℓ i) (hD i).2.2.1 _ (hφ i) _ ?_]
          · simp [lam]
          · rw [Polynomial.degree_X_pow]
            exact_mod_cast hk i
        simp only [h6]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.prod_mul_distrib, aeval_monomial_one']
      rw [heq, hΨ]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      rw [Fintype.mem_piFinset] at ha
      have ha' : a ∈ D.setA := by
        rw [PolyEvalData.setA, Set.mem_univ_pi]
        intro i
        exact ha i
      rw [hf2 a ha', mul_zero]

end code

end P2M_d99b6429

open P2M_d99b6429 in
theorem solution {F : Type*} [Field F] [Fintype F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    D.code.CZ =
        weightCode D.tensorWeight
          ((polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i))).map
            (evalAt F D.point)) ∧
      D.code.CZ ⊓ dual D.code.CX =
        weightCode D.tensorWeight
          ((polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA).map
            (evalAt F D.point)) :=
  ⟨CZ_eq D hD, CZ_inf_dual_CX D hD⟩
