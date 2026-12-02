-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_jac23_crt
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:25.574614+00:00
-- url     : https://prove2.me/submissions/fe0495d6-f055-464b-a44c-fac205442201

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section Jac23CrtProof

private lemma equivFunOnFinite_symm_apply4 {α : Type*} [Zero α] (f : Fin 4 → α) (i : Fin 4) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := rfl

def exp4Set (n : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1 + t.2.1 + t.2.2 ≤ n)).image
    (fun t => Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2, n - (t.1 + t.2.1 + t.2.2)])

lemma mem_exp4Set_iff (n : ℕ) (m : Fin 4 →₀ ℕ) :
    m ∈ exp4Set n ↔ m 0 + m 1 + m 2 + m 3 = n := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b, c⟩, ht, rfl⟩
    have hle : a + b + c ≤ n := (Finset.mem_filter.mp ht).2
    change a + b + c + (n - (a + b + c)) = n
    omega
  · intro hm
    have h012 : m 0 + m 1 + m 2 ≤ n := by omega
    have h0lt : m 0 < n + 1 := by omega
    have h1lt : m 1 < n + 1 := by omega
    have h2lt : m 2 < n + 1 := by omega
    refine Finset.mem_image.mpr ⟨(m 0, m 1, m 2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, h012⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h0lt,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1lt, Finset.mem_range.mpr h2lt⟩⟩
    · ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change n - (m 0 + m 1 + m 2) = m 3; omega

lemma exp4Set_degree_eq (n : ℕ) {m : Fin 4 →₀ ℕ} (hm : m ∈ exp4Set n) :
    Finsupp.degree m = n := by
  have hsum := (mem_exp4Set_iff n m).mp hm
  change ∑ i ∈ m.support, m i = n
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]
  exact hsum

lemma mem_exp4Set_of_weight_eq (n : ℕ) {m : Fin 4 →₀ ℕ}
    (hw : Finsupp.weight (1 : Fin 4 → ℕ) m = n) : m ∈ exp4Set n := by
  rw [mem_exp4Set_iff]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hw
  simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw

private lemma card_pair_le (k : ℕ) :
    (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter
      (fun p => p.1 + p.2 ≤ k)).card = (k + 2).choose 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hsplit : ((Finset.range (k + 2)) ×ˢ (Finset.range (k + 2))).filter (fun p => p.1 + p.2 ≤ k + 1) =
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 ≤ k)) ∪
        ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, hle⟩
        by_cases hlt : a + b ≤ k
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨_, _⟩, hle⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 ≤ k))
        ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      rcases Finset.mem_image.mp hp2 with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_range.mp ha
      dsimp only at h1; omega
    have hcard_eq : ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)).card = k + 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcard_eq]
    have hch : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
    rw [Nat.choose_one_right] at hch
    rw [show k + 1 + 2 = k + 3 by omega, hch]
    omega

/-! ### Block 4: Unit Jacobian `J₂₃`, `IsReduced A_F` & Artinian CRT Trace Decomposition -/

/-- Quotient-rule `L`-derivation `d/dz : F → F` on `F = Frac(L[X])` with `(d/dz)(z) = 1`. -/
lemma exists_deriv_z_on_ratfunc {L F : Type*} [Field L] [Field F] [Algebra L F]
    [Algebra (Polynomial L) F] [IsScalarTower L (Polynomial L) F] [IsFractionRing (Polynomial L) F] :
    ∃ δ : Derivation L F F, δ (algebraMap (Polynomial L) F Polynomial.X) = 1 := by
  classical
  let alg : Polynomial L →+* F := algebraMap (Polynomial L) F
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial L) F
  have halg_ne : ∀ q : Polynomial L, q ≠ 0 → alg q ≠ 0 :=
    fun q hq h0 => hq (halg_inj (h0.trans (map_zero alg).symm))
  let quotDeriv : Polynomial L → Polynomial L → F := fun p q =>
    (alg p.derivative * alg q - alg p * alg q.derivative) * (alg q ^ 2)⁻¹
  have hwell : ∀ p₁ q₁ p₂ q₂ : Polynomial L, q₁ ≠ 0 → q₂ ≠ 0 →
      alg p₁ * alg q₂ = alg p₂ * alg q₁ → quotDeriv p₁ q₁ = quotDeriv p₂ q₂ := by
    intro p₁ q₁ p₂ q₂ hq1 hq2 heq
    have hpoly : p₁ * q₂ = p₂ * q₁ := halg_inj (by rw [map_mul, map_mul]; exact heq)
    have hder := congrArg Polynomial.derivative hpoly
    simp only [Polynomial.derivative_mul] at hder
    have hderF := congrArg alg hder
    simp only [map_add, map_mul] at hderF
    have hq1F : alg q₁ ≠ 0 := halg_ne q₁ hq1
    have hq2F : alg q₂ ≠ 0 := halg_ne q₂ hq2
    simp only [quotDeriv]
    field_simp [hq1F, hq2F]
    linear_combination alg q₁ * alg q₂ * hderF - (alg q₁ * alg q₂.derivative + alg q₂ * alg q₁.derivative) * heq
  let rawFun : F → F := fun x =>
    let pq := Classical.choose (IsLocalization.surj (nonZeroDivisors (Polynomial L)) x)
    quotDeriv pq.1 pq.2.1
  have hraw_eq : ∀ (x : F) (p q : Polynomial L), q ≠ 0 → x * alg q = alg p → rawFun x = quotDeriv p q := by
    intro x p q hq hx
    let pq := Classical.choose (IsLocalization.surj (nonZeroDivisors (Polynomial L)) x)
    have hpq : x * alg pq.2.1 = alg pq.1 := Classical.choose_spec (IsLocalization.surj (nonZeroDivisors (Polynomial L)) x)
    have hq0 : pq.2.1 ≠ 0 := nonZeroDivisors.ne_zero pq.2.2
    have hcross : alg pq.1 * alg q = alg p * alg pq.2.1 := by
      calc alg pq.1 * alg q = x * alg pq.2.1 * alg q := by rw [← hpq]
        _ = (x * alg q) * alg pq.2.1 := by ring
        _ = alg p * alg pq.2.1 := by rw [hx]
    exact hwell pq.1 pq.2.1 p q hq0 hq hcross
  have hraw_add : ∀ x y : F, rawFun (x + y) = rawFun x + rawFun y := by
    intro x y
    obtain ⟨⟨p₁, q₁⟩, h1⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) x
    obtain ⟨⟨p₂, q₂⟩, h2⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) y
    have hq1 : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq2 : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hq1F : alg q₁.1 ≠ 0 := halg_ne q₁.1 hq1
    have hq2F : alg q₂.1 ≠ 0 := halg_ne q₂.1 hq2
    have hsum : (x + y) * alg (q₁.1 * q₂.1) = alg (p₁ * q₂.1 + p₂ * q₁.1) := by
      rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]; ring
    rw [hraw_eq (x + y) _ _ (mul_ne_zero hq1 hq2) hsum, hraw_eq x p₁ q₁.1 hq1 h1, hraw_eq y p₂ q₂.1 hq2 h2]
    simp only [quotDeriv, Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq1F, hq2F]; ring
  have hraw_smul : ∀ (a : L) (x : F), rawFun (a • x) = a • rawFun x := by
    intro a x
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) x
    have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    have ha : alg (Polynomial.C a) = algebraMap L F a := by
      rw [IsScalarTower.algebraMap_apply L (Polynomial L) F]; rfl
    have hmul : (a • x) * alg q.1 = alg (Polynomial.C a * p) := by
      rw [Algebra.smul_def, map_mul, ha, mul_assoc, h]
    rw [hraw_eq (a • x) _ _ hq hmul, hraw_eq x p q.1 hq h]
    simp only [quotDeriv, Polynomial.derivative_C_mul, map_mul, ha, Algebra.smul_def]
    ring
  have hraw_one : rawFun 1 = 0 := by
    rw [hraw_eq 1 1 1 one_ne_zero (by simp)]
    simp [quotDeriv]
  have hraw_leib : ∀ x y : F, rawFun (x * y) = x • rawFun y + y • rawFun x := by
    intro x y
    obtain ⟨⟨p₁, q₁⟩, h1⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) x
    obtain ⟨⟨p₂, q₂⟩, h2⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) y
    have hq1 : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq2 : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hq1F : alg q₁.1 ≠ 0 := halg_ne q₁.1 hq1
    have hq2F : alg q₂.1 ≠ 0 := halg_ne q₂.1 hq2
    have hprod : (x * y) * alg (q₁.1 * q₂.1) = alg (p₁ * p₂) := by
      rw [map_mul, map_mul, ← h1, ← h2]; ring
    rw [hraw_eq (x * y) _ _ (mul_ne_zero hq1 hq2) hprod, hraw_eq x p₁ q₁.1 hq1 h1, hraw_eq y p₂ q₂.1 hq2 h2]
    have hx_eq : x = alg p₁ * (alg q₁.1)⁻¹ := by
      apply mul_right_cancel₀ hq1F; rw [h1, mul_assoc, inv_mul_cancel₀ hq1F, mul_one]
    have hy_eq : y = alg p₂ * (alg q₂.1)⁻¹ := by
      apply mul_right_cancel₀ hq2F; rw [h2, mul_assoc, inv_mul_cancel₀ hq2F, mul_one]
    rw [smul_eq_mul, smul_eq_mul, hx_eq, hy_eq]
    simp only [quotDeriv, Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq1F, hq2F]; ring
  refine ⟨{ toFun := rawFun
            map_add' := hraw_add
            map_smul' := hraw_smul
            map_one_eq_zero' := hraw_one
            leibniz' := hraw_leib }, ?_⟩
  change rawFun (alg Polynomial.X) = 1
  rw [hraw_eq (alg Polynomial.X) Polynomial.X 1 one_ne_zero (by simp)]
  simp [quotDeriv]

/-- Extending an `L`-derivation `δ : F → F` to any finite field extension `E / F` in char 0
via a primitive element `E = F(α)`. -/
lemma exists_derivation_extension_of_finite_charZero {L F E : Type*} [Field L] [Field F] [CharZero F]
    [Algebra L F] [Field E] [Algebra F E] [Algebra L E] [IsScalarTower L F E] [FiniteDimensional F E]
    (δ : Derivation L F F) :
    ∃ δE : Derivation L E E, ∀ x : F, δE (algebraMap F E x) = algebraMap F E (δ x) := by
  classical
  have : Algebra.IsSeparable F E := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hae_surj : Function.Surjective (Polynomial.aeval α : Polynomial F →ₐ[F] E) := by
    intro x
    have hx : x ∈ F⟮α⟯ := by rw [hα]; trivial
    have hx' : x ∈ Algebra.adjoin F ({α} : Set E) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic
      exact hsub ▸ hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
    exact hx'
  let g : Polynomial F := minpoly F α
  have hg_sep : g.Separable := Algebra.IsSeparable.isSeparable F α
  have hg'_ne : Polynomial.aeval α g.derivative ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hg_sep
    intro h0
    have hev := congrArg (Polynomial.aeval α) hab
    rw [map_add, map_mul, map_mul, map_one, minpoly.aeval, h0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  -- Coefficientwise derivation `mapδ : F[X] → F[X]`:
  let mapδ : Polynomial F → Polynomial F := fun p =>
    ∑ k ∈ p.support, Polynomial.C (δ (p.coeff k)) * Polynomial.X ^ k
  have hmapδ_coeff : ∀ (p : Polynomial F) (k : ℕ), (mapδ p).coeff k = δ (p.coeff k) := by
    intro p k
    change Polynomial.lcoeff F k (∑ j ∈ p.support, Polynomial.C (δ (p.coeff j)) * Polynomial.X ^ j) = _
    rw [map_sum]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · change (Polynomial.C (δ (p.coeff k)) * Polynomial.X ^ k).coeff k = _; simp
      · intro j _ hjk; change (Polynomial.C (δ (p.coeff j)) * Polynomial.X ^ j).coeff k = 0; simp [hjk.symm]
      · intro h; exact (h hk).elim
    · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      change (Polynomial.C (δ (p.coeff j)) * Polynomial.X ^ j).coeff k = 0; simp [hjk.symm]
  have hmapδ_add : ∀ p q : Polynomial F, mapδ (p + q) = mapδ p + mapδ q := fun p q => by
    ext k; rw [Polynomial.coeff_add, hmapδ_coeff, hmapδ_coeff, hmapδ_coeff, Polynomial.coeff_add, map_add]
  have hmapδ_C : ∀ a : F, mapδ (Polynomial.C a) = Polynomial.C (δ a) := fun a => by
    ext k; rw [hmapδ_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs <;> simp
  have hmapδ_mul : ∀ p q : Polynomial F, mapδ (p * q) = mapδ p * q + p * mapδ q := fun p q => by
    ext k
    rw [hmapδ_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [hmapδ_coeff, hmapδ_coeff, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
    ring
  let c : E := -(Polynomial.aeval α (mapδ g)) * (Polynomial.aeval α g.derivative)⁻¹
  let D_poly : Polynomial F → E := fun p =>
    Polynomial.aeval α (mapδ p) + Polynomial.aeval α p.derivative * c
  have hD_add : ∀ p q, D_poly (p + q) = D_poly p + D_poly q := fun p q => by
    simp only [D_poly, hmapδ_add, map_add]; ring
  have hD_mul : ∀ p q, D_poly (p * q) = Polynomial.aeval α p * D_poly q + Polynomial.aeval α q * D_poly p := by
    intro p q
    simp only [D_poly, hmapδ_mul, Polynomial.derivative_mul, map_add, map_mul]; ring
  have hD_C : ∀ a : F, D_poly (Polynomial.C a) = algebraMap F E (δ a) := fun a => by
    simp only [D_poly, hmapδ_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero, Polynomial.aeval_C]
  have hD_g : D_poly g = 0 := by
    simp only [D_poly, c]
    rw [mul_comm (Polynomial.aeval α g.derivative), mul_assoc, inv_mul_cancel₀ hg'_ne, mul_one, add_neg_cancel]
  have hD_zero : ∀ p : Polynomial F, Polynomial.aeval α p = 0 → D_poly p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := minpoly.dvd F α hp
    rw [hD_mul, minpoly.aeval, hD_g, zero_mul, mul_zero, add_zero]
  have hD_eq : ∀ p q : Polynomial F, Polynomial.aeval α p = Polynomial.aeval α q → D_poly p = D_poly q := by
    intro p q hpq
    have hsub : D_poly (p - q) = 0 := hD_zero (p - q) (by rw [map_sub, hpq, sub_self])
    have hadd : D_poly (p - q) + D_poly q = D_poly p := by rw [← hD_add, sub_add_cancel]
    rw [hsub, zero_add] at hadd; exact hadd.symm
  let lift : E → Polynomial F := fun x => Classical.choose (hae_surj x)
  have hlift : ∀ x : E, Polynomial.aeval α (lift x) = x := fun x => Classical.choose_spec (hae_surj x)
  refine ⟨{ toFun := fun x => D_poly (lift x)
            map_add' := fun x y => by
              rw [hD_eq (lift (x + y)) (lift x + lift y) (by rw [map_add, hlift, hlift, hlift]), hD_add]
            map_smul' := fun a x => by
              have hax : Polynomial.aeval α (Polynomial.C (algebraMap L F a) * lift x) = a • x := by
                rw [map_mul, Polynomial.aeval_C, hlift, ← IsScalarTower.algebraMap_apply L F E, Algebra.smul_def]
              rw [hD_eq (lift (a • x)) (Polynomial.C (algebraMap L F a) * lift x) ((hlift _).trans hax.symm),
                hD_mul, hD_C, Derivation.map_algebraMap, map_zero, mul_zero, add_zero, Polynomial.aeval_C,
                ← IsScalarTower.algebraMap_apply L F E, Algebra.smul_def]
              rfl
            map_one_eq_zero' := by
              change D_poly (lift 1) = 0
              rw [hD_eq (lift 1) (Polynomial.C 1) (by rw [hlift, map_one, map_one]), hD_C, Derivation.map_one_eq_zero, map_zero]
            leibniz' := fun x y => by
              change D_poly (lift (x * y)) = x • D_poly (lift y) + y • D_poly (lift x)
              rw [hD_eq (lift (x * y)) (lift x * lift y) (by rw [map_mul, hlift, hlift, hlift]),
                hD_mul, hlift, hlift, smul_eq_mul, smul_eq_mul] }, fun x => ?_⟩
  change D_poly (lift (algebraMap F E x)) = algebraMap F E (δ x)
  rw [hD_eq (lift (algebraMap F E x)) (Polynomial.C x) (by rw [hlift, Polynomial.aeval_C]), hD_C]

private lemma deriv_aeval_chain {L E : Type*} [Field L] [CommRing E] [Algebra L E]
    (δE : Derivation L E E) (v : Fin 4 → E) (P : MvPolynomial (Fin 4) L) :
    δE (MvPolynomial.aeval v P) = ∑ j : Fin 4, MvPolynomial.aeval v (MvPolynomial.pderiv j P) * δE (v j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      MvPolynomial.pderiv_X, MvPolynomial.aeval_X]
    have hsingle : ∑ j : Fin 4,
        MvPolynomial.aeval v p *
          MvPolynomial.aeval v (Pi.single (M := fun _ => MvPolynomial (Fin 4) L) j 1 k) *
          δE (v j) = MvPolynomial.aeval v p * δE (v k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [hsingle]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring

private lemma mvpoly_euler_id {L : Type*} [CommRing L] {d : ℕ} {P : MvPolynomial (Fin 4) L}
    (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j P = (d : MvPolynomial (Fin 4) L) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hwt := hP (MvPolynomial.mem_support_iff.mp he)
  have hsum_e : e 0 + e 1 + e 2 + e 3 = d := (mem_exp4Set_iff d e).mp (mem_exp4Set_of_weight_eq d hwt)
  have hmon : ∀ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial e (P.coeff e)) =
      (e j : MvPolynomial (Fin 4) L) * MvPolynomial.monomial e (P.coeff e) := by
    intro j
    rw [MvPolynomial.pderiv_monomial, mul_comm (MvPolynomial.X j)]
    by_cases hj : e j = 0
    · simp [hj]
    · have hsub : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
        ext i; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        by_cases hi : j = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hsub,
        ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_comm (P.coeff e),
        ← MvPolynomial.C_mul_monomial, map_natCast]
  simp_rw [hmon, ← Finset.sum_mul, Fin.sum_univ_four]
  congr 1; rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hsum_e]

private lemma jacobian_rank_drop_all_minors {E : Type*} [Field E]
    (z u₂ u₃ d₂ d₃ : E) (q r : Fin 4 → E)
    (hJ23 : q 2 * r 3 - q 3 * r 2 = 0)
    (hq_eul : q 0 + z * q 1 + u₂ * q 2 + u₃ * q 3 = 0)
    (hr_eul : r 0 + z * r 1 + u₂ * r 2 + u₃ * r 3 = 0)
    (hq_der : q 1 + q 2 * d₂ + q 3 * d₃ = 0)
    (hr_der : r 1 + r 2 * d₂ + r 3 * d₃ = 0)
    (a b : Fin 4) : q a * r b - q b * r a = 0 := by
  have hdep23 : ∃ lam mu : E, (lam ≠ 0 ∨ mu ≠ 0) ∧ lam * q 2 + mu * r 2 = 0 ∧ lam * q 3 + mu * r 3 = 0 := by
    by_cases hq2 : q 2 ≠ 0
    · exact ⟨r 2, -q 2, Or.inr (neg_ne_zero.mpr hq2), by ring, by linear_combination -hJ23⟩
    · push Not at hq2
      by_cases hq3 : q 3 ≠ 0
      · exact ⟨r 3, -q 3, Or.inr (neg_ne_zero.mpr hq3), by linear_combination hJ23, by ring⟩
      · push Not at hq3
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [hq2], by simp [hq3]⟩
  obtain ⟨lam, mu, hne, h2, h3⟩ := hdep23
  have h1 : lam * q 1 + mu * r 1 = 0 := by
    linear_combination lam * hq_der + mu * hr_der - d₂ * h2 - d₃ * h3
  have h0 : lam * q 0 + mu * r 0 = 0 := by
    linear_combination lam * hq_eul + mu * hr_eul - z * h1 - u₂ * h2 - u₃ * h3
  have hall : ∀ k : Fin 4, lam * q k + mu * r k = 0 := fun k => by
    fin_cases k <;> assumption
  rcases hne with hlam | hmu
  · apply mul_left_cancel₀ hlam
    rw [mul_zero]; linear_combination r b * hall a - r a * hall b
  · apply mul_left_cancel₀ hmu
    rw [mul_zero]; linear_combination -q b * hall a + q a * hall b

private lemma pderiv_dehom_comm {L F : Type*} [CommRing L] [CommRing F] [Algebra L F]
    (z : F) (j : Fin 2) (P : MvPolynomial (Fin 4) L) :
    let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    MvPolynomial.pderiv j (dehom P) = dehom (MvPolynomial.pderiv ⟨j.1 + 2, by omega⟩ P) := by
  intro dehom
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    have hXk : MvPolynomial.pderiv j (dehom (MvPolynomial.X k)) =
        dehom (MvPolynomial.pderiv ⟨j.1 + 2, by omega⟩ (MvPolynomial.X k)) := by
      fin_cases j <;> fin_cases k <;> simp [dehom, MvPolynomial.pderiv_X]
    rw [hXk]

/-- **Block 4A (Unit Jacobian `J₂₃` on the Generic Fiber over `F = Frac(L[X])`):**
If `Q₂, h ∈ L[x₀, x₁, x₂, x₃]` are homogeneous of degrees `d₁, d₂` (`CharZero L`) defining a smooth
curve (`(X 0)^N ∈ (Q₂, h, all 2×2 minors)`) and the affine quotient `A_F = F[u₂, u₃] / (Q₂_aff, h_aff)`
is finite-dimensional over `F = Frac(L[X])`, then the Jacobian `J₂₃ = ∂₂ Q₂_aff ∂₃ h_aff - ∂₃ Q₂_aff ∂₂ h_aff`
is a **UNIT** in `A_F`! -/
theorem isUnit_jac23_in_affine_quot {L F : Type*} [Field L] [CharZero L]
    [Field F] [Algebra L F] [Algebra (Polynomial L) F] [IsScalarTower L (Polynomial L) F]
    [IsFractionRing (Polynomial L) F]
    {d₁ d₂ : ℕ} {Q₂ h : MvPolynomial (Fin 4) L}
    (hQ₂ : Q₂.IsHomogeneous d₁) (hh : h.IsHomogeneous d₂)
    (hSmooth : ∃ N : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 4) L) ^ N ∈
      Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
        MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h))
    (hFin :
      let z : F := algebraMap (Polynomial L) F Polynomial.X
      let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
          ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
      FiniteDimensional F (MvPolynomial (Fin 2) F ⧸
        Ideal.span (Set.range ![dehom Q₂, dehom h]))) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let f : Fin 2 → MvPolynomial (Fin 2) F := ![dehom Q₂, dehom h]
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (f i)).det) := by
  classical
  intro z dehom f
  let I := Ideal.span (Set.range f)
  let A := MvPolynomial (Fin 2) F ⧸ I
  have : FiniteDimensional F A := hFin
  let J23 : MvPolynomial (Fin 2) F := (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (f i)).det
  by_contra hnu
  obtain ⟨𝔪, h𝔪_max, hJ_mem⟩ := Ideal.exists_le_maximal (Ideal.span ({Ideal.Quotient.mk I J23} : Set A))
    (Ideal.span_singleton_ne_top hnu)
  have hJ_in_m : Ideal.Quotient.mk I J23 ∈ 𝔪 := hJ_mem (Ideal.subset_span (Set.mem_singleton _))
  let E := A ⧸ 𝔪
  let : Field E := Ideal.Quotient.field 𝔪
  have : FiniteDimensional F E :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  obtain ⟨δ, hδz⟩ := exists_deriv_z_on_ratfunc (L := L) (F := F)
  obtain ⟨δE, hδE_ext⟩ := exists_derivation_extension_of_finite_charZero (E := E) δ
  let qE : MvPolynomial (Fin 2) F →ₐ[F] E := (Ideal.Quotient.mkₐ F 𝔪).comp (Ideal.Quotient.mkₐ F I)
  let u₂ : E := qE (MvPolynomial.X 0)
  let u₃ : E := qE (MvPolynomial.X 1)
  let v : Fin 4 → E := ![1, algebraMap F E z, u₂, u₃]
  -- `qE (dehom P) = MvPolynomial.aeval v P` for every `P ∈ L[x₀, x₁, x₂, x₃]`:
  have hqE_dehom : ∀ P : MvPolynomial (Fin 4) L, qE (dehom P) = MvPolynomial.aeval v P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.aeval_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply L F E]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      fin_cases j <;> simp [dehom, v, u₂, u₃, ← MvPolynomial.algebraMap_eq]
  -- Commutativity of `pderiv` with `dehom`:
  have hpderiv_dehom : ∀ (j : Fin 2) (P : MvPolynomial (Fin 4) L),
      MvPolynomial.pderiv j (dehom P) = dehom (MvPolynomial.pderiv ⟨j.1 + 2, by omega⟩ P) :=
    pderiv_dehom_comm z
  -- Chain rule for `δE (aeval v P)`:
  have hchain : ∀ P : MvPolynomial (Fin 4) L,
      δE (MvPolynomial.aeval v P) = ∑ j : Fin 4, MvPolynomial.aeval v (MvPolynomial.pderiv j P) * δE (v j) :=
    deriv_aeval_chain δE v
  -- Euler identity at `v`:
  have heuler : ∀ (d : ℕ) (P : MvPolynomial (Fin 4) L), P.IsHomogeneous d →
      ∑ j : Fin 4, v j * MvPolynomial.aeval v (MvPolynomial.pderiv j P) = (d : E) * MvPolynomial.aeval v P := by
    intro d P hP
    have hev := congrArg (MvPolynomial.aeval v) (mvpoly_euler_id hP)
    simp only [map_sum, map_mul, map_natCast, MvPolynomial.aeval_X] at hev
    exact hev
  -- Vanishing of `Q₂(v)`, `h(v)`, and `J₂₃(v)` in `E`:
  have hQ2_v : MvPolynomial.aeval v Q₂ = 0 := by
    rw [← hqE_dehom]
    have hmem : dehom Q₂ ∈ I := Ideal.subset_span ⟨0, rfl⟩
    change Ideal.Quotient.mk 𝔪 (Ideal.Quotient.mk I (dehom Q₂)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hh_v : MvPolynomial.aeval v h = 0 := by
    rw [← hqE_dehom]
    have hmem : dehom h ∈ I := Ideal.subset_span ⟨1, rfl⟩
    change Ideal.Quotient.mk 𝔪 (Ideal.Quotient.mk I (dehom h)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  let q : Fin 4 → E := fun j => MvPolynomial.aeval v (MvPolynomial.pderiv j Q₂)
  let r : Fin 4 → E := fun j => MvPolynomial.aeval v (MvPolynomial.pderiv j h)
  have hJ23_v : q 2 * r 3 - q 3 * r 2 = 0 := by
    have h0 : qE J23 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hJ_in_m
    have hdet : J23 = MvPolynomial.pderiv 0 (dehom Q₂) * MvPolynomial.pderiv 1 (dehom h) -
        MvPolynomial.pderiv 1 (dehom Q₂) * MvPolynomial.pderiv 0 (dehom h) := by
      simp [J23, Matrix.det_fin_two, f]
    rw [hdet, hpderiv_dehom 0 Q₂, hpderiv_dehom 1 h, hpderiv_dehom 1 Q₂, hpderiv_dehom 0 h,
      map_sub, map_mul, map_mul, hqE_dehom, hqE_dehom, hqE_dehom, hqE_dehom] at h0
    exact h0
  have hq_eul : q 0 + algebraMap F E z * q 1 + u₂ * q 2 + u₃ * q 3 = 0 := by
    have h1 := heuler d₁ Q₂ hQ₂
    rw [hQ2_v, mul_zero, Fin.sum_univ_four] at h1
    simp only [v, vec4_0, vec4_1, vec4_2, vec4_3, one_mul] at h1
    exact h1
  have hr_eul : r 0 + algebraMap F E z * r 1 + u₂ * r 2 + u₃ * r 3 = 0 := by
    have h1 := heuler d₂ h hh
    rw [hh_v, mul_zero, Fin.sum_univ_four] at h1
    simp only [v, vec4_0, vec4_1, vec4_2, vec4_3, one_mul] at h1
    exact h1
  have hdv0 : δE (v 0) = 0 := Derivation.map_one_eq_zero δE
  have hdv1 : δE (v 1) = 1 := by
    change δE (algebraMap F E z) = 1
    rw [hδE_ext, hδz, map_one]
  have hq_der : q 1 + q 2 * δE u₂ + q 3 * δE u₃ = 0 := by
    have h1 := hchain Q₂
    rw [hQ2_v, map_zero, Fin.sum_univ_four] at h1
    simp only [hdv0, hdv1, mul_zero, mul_one, zero_add] at h1
    exact h1.symm
  have hr_der : r 1 + r 2 * δE u₂ + r 3 * δE u₃ = 0 := by
    have h1 := hchain h
    rw [hh_v, map_zero, Fin.sum_univ_four] at h1
    simp only [hdv0, hdv1, mul_zero, mul_one, zero_add] at h1
    exact h1.symm
  have hminors : ∀ a b : Fin 4, q a * r b - q b * r a = 0 :=
    jacobian_rank_drop_all_minors (algebraMap F E z) u₂ u₃ (δE u₂) (δE u₃) q r
      hJ23_v hq_eul hr_eul hq_der hr_der
  -- Contradiction from `(X 0)^N ∈ Ideal.span ({Q₂, h} ∪ minors)`!
  obtain ⟨N, hN⟩ := hSmooth
  have hvan : ∀ P ∈ Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
      MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
      MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h), MvPolynomial.aeval v P = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun a _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hP
    intro y hy
    rcases hy with (rfl | rfl) | ⟨⟨a, b⟩, rfl⟩
    · exact hQ2_v
    · exact hh_v
    · simp only [map_sub, map_mul]; exact hminors a b
  have h10 := hvan _ hN
  rw [map_pow, MvPolynomial.aeval_X] at h10
  simp only [v, Matrix.cons_val_zero, one_pow] at h10
  exact one_ne_zero h10

/-- Trace of an element of a finite product of finite-dimensional `F`-algebras equals the sum
of component traces. -/
theorem trace_pi_sum {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, CommRing (M i)] [∀ i, Algebra F (M i)] [∀ i, FiniteDimensional F (M i)]
    (x : ∀ i : ι, M i) :
    Algebra.trace F (∀ i : ι, M i) x = ∑ i : ι, Algebra.trace F (M i) (x i) := by
  classical
  let idx : ι → Type _ := fun i => Module.Free.ChooseBasisIndex F (M i)
  let bi : ∀ i, Module.Basis (idx i) F (M i) := fun i => Module.Free.chooseBasis F (M i)
  let : ∀ i, Fintype (idx i) := fun i => Module.Free.ChooseBasisIndex.fintype F (M i)
  let B : Module.Basis (Σ i : ι, idx i) F (∀ i : ι, M i) :=
    Module.Basis.ofRepr
      { toFun := fun v => Finsupp.equivFunOnFinite.symm fun p => (bi p.1).repr (v p.1) p.2
        map_add' := fun v w => by
          ext ⟨i, j⟩
          change (bi i).repr (v i + w i) j = (bi i).repr (v i) j + (bi i).repr (w i) j
          rw [map_add, Finsupp.add_apply]
        map_smul' := fun c v => by
          ext ⟨i, j⟩
          change (bi i).repr (c • v i) j = c * (bi i).repr (v i) j
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        invFun := fun c i => ∑ j : idx i, c ⟨i, j⟩ • bi i j
        left_inv := fun v => by
          funext i
          change ∑ j : idx i, (bi i).repr (v i) j • bi i j = v i
          exact (bi i).sum_repr (v i)
        right_inv := fun c => by
          ext ⟨i, j⟩
          change (bi i).repr (∑ k : idx i, c ⟨i, k⟩ • bi i k) j = c ⟨i, j⟩
          have hfsum : ∀ (s : Finset (idx i)) (g : idx i → (idx i →₀ F)),
              (∑ k ∈ s, g k) j = ∑ k ∈ s, g k j := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          rw [map_sum, hfsum, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact (h (Finset.mem_univ j)).elim }
  rw [Algebra.trace_eq_matrix_trace B x, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.trace_eq_matrix_trace (bi i) (x i), Matrix.trace]
  simp_rw [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
  have hBij : B ⟨i, j⟩ = Pi.single i (bi i j) := by
    funext k
    change (∑ l : idx k, (Finsupp.single (⟨i, j⟩ : Σ i, idx i) (1 : F)) ⟨k, l⟩ • bi k l) = _
    by_cases hki : k = i
    · subst hki
      rw [Pi.single_eq_same, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        have hne : (⟨k, l⟩ : Σ i, idx i) ≠ ⟨k, j⟩ := fun h => hlj (eq_of_heq (Sigma.mk.inj h).2)
        simp [Finsupp.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rw [Pi.single_eq_of_ne hki]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (⟨k, l⟩ : Σ i, idx i) ≠ ⟨i, j⟩ := fun h => hki (Sigma.mk.inj h).1
      simp [Finsupp.single_eq_of_ne hne]
  change (bi i).repr ((x * B ⟨i, j⟩) i) j = (bi i).repr (x i * bi i j) j
  rw [hBij, Pi.mul_apply, Pi.single_eq_same]

private lemma trace_eq_of_ringEquiv_field {F S T : Type*} [Field F] [CommRing S] [CommRing T]
    [Algebra F S] [Algebra F T] (e : S ≃+* T)
    (hcomm : ∀ c : F, e (algebraMap F S c) = algebraMap F T c) (x : S) :
    Algebra.trace F S x = Algebra.trace F T (e x) := by
  let eA : S ≃ₐ[F] T :=
    { toRingEquiv := e
      commutes' := hcomm }
  exact (Algebra.trace_eq_of_algEquiv eA x).symm

/-- **Block 4B (Reducedness & Artinian CRT Field Decomposition with Trace Sum):**
Given `f : Fin 2 → F[u₂, u₃]` with monic eliminants `p` and unit Jacobian `J₂₃` in
`A = F[u₂, u₃] / (f)`, `A` is reduced and Artinian, `MaximalSpectrum A` is finite,
`A ≃ₐ[F] ∀ 𝔪, A ⧸ 𝔪.asIdeal`, and `Tr_{A/F}(x) = ∑ 𝔪, Tr_{(A/𝔪)/F}(mk x)`! -/
theorem isReduced_and_crt_of_unit_jac23 {F : Type*} [Field F]
    {f : Fin 2 → MvPolynomial (Fin 2) F}
    {p : Fin 2 → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F))
    (hU : ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin 2, U i j * f j)
    (hJunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det)) :
    let A := MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range f)
    IsReduced A ∧ IsArtinianRing A ∧ Finite (MaximalSpectrum A) ∧
      (∀ (x : A) [Fintype (MaximalSpectrum A)],
        Algebra.trace F A x =
          ∑ 𝔪 : MaximalSpectrum A, Algebra.trace F (A ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal x)) := by
  intro A
  have hmem_p : ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ Ideal.span (Set.range f) := fun i => by
    rw [hU i]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional F A := finiteDimensional_quot_of_monic_univar hp hmem_p
  have : IsReduced A := schejaStorch_isReduced hp hpos U hU hJunit
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  have hFinMax : Finite (MaximalSpectrum A) :=
    Finite.of_injective MaximalSpectrum.toPrimeSpectrum
      (fun a b h => MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h))
  refine ⟨inferInstance, inferInstance, hFinMax, fun x _ => ?_⟩
  classical
  have : ∀ 𝔪 : MaximalSpectrum A, FiniteDimensional F (A ⧸ 𝔪.asIdeal) := fun 𝔪 =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F 𝔪.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  let e : A ≃ₐ[F] ∀ 𝔪 : MaximalSpectrum A, A ⧸ 𝔪.asIdeal :=
    (IsArtinianRing.equivPi A).restrictScalars F
  rw [trace_eq_of_ringEquiv_field (F := F) (S := A) (T := ∀ 𝔪 : MaximalSpectrum A, A ⧸ 𝔪.asIdeal)
      e.toRingEquiv (fun c => e.commutes c) x, trace_pi_sum]
  rfl

end Jac23CrtProof

end FptGlobalOneForm

end

universe u

theorem solution : FptGlobalOneForm.Jac23CrtBundle.{u} where
  isUnit_jac23_in_affine_quot := fun {_ _} _ _ _ _ _ _ _ {_ _ _ _} hQ₂ hh hSmooth hFin =>
    FptGlobalOneForm.isUnit_jac23_in_affine_quot hQ₂ hh hSmooth hFin
  isReduced_and_crt_of_unit_jac23 := fun {_} _ {_ _} hp hpos U hU hJ =>
    FptGlobalOneForm.isReduced_and_crt_of_unit_jac23 hp hpos U hU hJ
