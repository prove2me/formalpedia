-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_graded_hilbert
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:57:33.358414+00:00
-- url     : https://prove2.me/submissions/7843fd62-f74c-4aab-ba92-97bf8b6ee558

import Definitions.hex_c0.hex_8d.Def_HodgeComputerFPT_ResidueLaw_Koszul
import Theorems.hex_42.hex_7c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_koszul_exact
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace FptResidueLaw

universe u

section GradedHilbertProof

variable {L : Type u} [Field L]

private theorem koszul_exact_of_powers_mem (f : Fin 4 → MvPolynomial (Fin 4) L) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)) :
    let fs := [f 0, f 1, f 2, f 3]
    let S := MvPolynomial (Fin 4) L
    (∀ x : KoszulObj fs S 0, koszulD fs S 0 x = 0 → x = 0) ∧
    (∀ x : KoszulObj fs S 1, koszulD fs S 1 x = 0 →
      ∃ y : KoszulObj fs S 0, koszulD fs S 0 y = x) ∧
    (∀ x : KoszulObj fs S 2, koszulD fs S 2 x = 0 →
      ∃ y : KoszulObj fs S 1, koszulD fs S 1 y = x) ∧
    (∀ x : KoszulObj fs S 3, koszulD fs S 3 x = 0 →
      ∃ y : KoszulObj fs S 2, koszulD fs S 2 y = x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_koszul_exact.{u}.koszul_exact_of_powers_mem f D hpow

/-- `binom4 m = (m + 3).choose 3` for `m ≥ 0`, `0` for `m < 0`. -/
def binom4 (m : ℤ) : ℤ :=
  if 0 ≤ m then ((m.toNat + 3).choose 3 : ℤ) else 0

/-- Finite set of 3-tuples `(a, b, c)` with `a + b + c ≤ n` (in bijection with degree-`n`
monomials in 4 variables via `(a, b, c) ↦ (a, b, c, n - a - b - c)`). -/
def deg4Idx (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1.1 + t.1.2 + t.2 ≤ n) |> Finset.map
    ⟨fun t => (t.1.1, t.1.2, t.2), fun a b h => by
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩

lemma card_deg4Idx (n : ℕ) : (deg4Idx n).card = (n + 3).choose 3 := by
  -- Helper: cardinality of pairs `(a, b)` with `a + b ≤ k` is `(k + 2).choose 2`!
  have hpair : ∀ k : ℕ,
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).card =
        (k + 2).choose 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hsplit : (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 + p.2 ≤ k + 1) =
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)) ∪
          ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _⟩, hab⟩
          by_cases hle : a + b ≤ k
          · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
          · exact Or.inr ⟨a, by omega, rfl, by omega⟩
        · rintro (⟨⟨_, _⟩, hle⟩ | ⟨a', ha', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k))
          ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        obtain ⟨a', ha', rfl, rfl⟩ := h2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_range]
      have hch : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 :=
        Nat.choose_succ_succ (k + 2) 1
      rw [Nat.choose_one_right] at hch
      omega
  -- Now prove `card (deg4Idx n) = (n + 3).choose 3` by induction on `n`!
  have htrip : ∀ k : ℕ,
      (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun t => t.1.1 + t.1.2 + t.2 ≤ k)).card = (k + 3).choose 3 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      let S_le := ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun t => t.1.1 + t.1.2 + t.2 ≤ k)
      let S_eq := ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter
        (fun p => p.1 + p.2 ≤ k + 1)).image (fun p => (p, k + 1 - p.1 - p.2))
      have hsplit : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)) ×ˢ Finset.range (k + 2)).filter
          (fun t => t.1.1 + t.1.2 + t.2 ≤ k + 1) = S_le ∪ S_eq := by
        ext ⟨⟨a, b⟩, c⟩
        simp only [S_le, S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, habc⟩
          by_cases hle : a + b + c ≤ k
          · exact Or.inl ⟨⟨⟨by omega, by omega⟩, by omega⟩, hle⟩
          · exact Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, by omega⟩
        · rintro (⟨⟨⟨_, _⟩, _⟩, hle⟩ | ⟨⟨a', b'⟩, ⟨⟨_, _⟩, hle⟩, ⟨rfl, rfl⟩, rfl⟩)
          · exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      have hdisj : Disjoint S_le S_eq := by
        rw [Finset.disjoint_left]
        rintro ⟨⟨a, b⟩, c⟩ h1 h2
        simp only [S_le, S_eq, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq] at h1 h2
        obtain ⟨⟨a', b'⟩, ⟨_, hle⟩, ⟨rfl, rfl⟩, rfl⟩ := h2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun p q h => (Prod.mk.inj h).1), hpair (k + 1)]
      have hkeq : k + 1 + 2 = k + 3 := by omega
      have hch : (k + 1 + 3).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
        Nat.choose_succ_succ (k + 3) 2
      rw [hkeq]
      omega
  unfold deg4Idx
  rw [Finset.card_map]
  exact htrip n

/-- Map `t = (a, b, c) ∈ deg4Idx n` to exponent `(a, b, c, n - a - b - c) : Fin 4 →₀ ℕ`. -/
def deg4ToExp (n : ℕ) (t : deg4Idx n) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1.1, t.1.2.1, t.1.2.2, n - t.1.1 - t.1.2.1 - t.1.2.2]

lemma deg4ToExp_apply (n : ℕ) (t : deg4Idx n) (k : Fin 4) :
    deg4ToExp n t k = ![t.1.1, t.1.2.1, t.1.2.2, n - t.1.1 - t.1.2.1 - t.1.2.2] k :=
  rfl

lemma deg4ToExp_weight (n : ℕ) (t : deg4Idx n) : Finsupp.weight 1 (deg4ToExp n t) = n := by
  have hle : t.1.1 + t.1.2.1 + t.1.2.2 ≤ n := by
    have ht := t.2
    unfold deg4Idx at ht
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨⟨a, b⟩, c⟩, ⟨_, hle⟩, heq⟩ := ht
    rcases t with ⟨⟨x, y, z⟩, _⟩
    dsimp only at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact hle
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, deg4ToExp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma deg4ToExp_injective (n : ℕ) : Function.Injective (deg4ToExp n) := by
  intro t₁ t₂ h
  have h0 : deg4ToExp n t₁ 0 = deg4ToExp n t₂ 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : deg4ToExp n t₁ 1 = deg4ToExp n t₂ 1 := congrFun (congrArg DFunLike.coe h) 1
  have h2 : deg4ToExp n t₁ 2 = deg4ToExp n t₂ 2 := congrFun (congrArg DFunLike.coe h) 2
  simp only [deg4ToExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `finrank L (homogSubZ L m) = binom4 m` via explicit monomial basis indexed by `deg4Idx n`! -/
lemma finrank_homogSubZ (m : ℤ) :
    (Module.finrank L (homogSubZ L m) : ℤ) = binom4 m := by
  by_cases hm : 0 ≤ m
  · have hsub : homogSubZ L m = MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat := by
      simp [homogSubZ, hm]
    have hbin : binom4 m = ((m.toNat + 3).choose 3 : ℤ) := by simp [binom4, hm]
    rw [hsub, hbin]
    set n := m.toNat
    let b : Module.Basis (deg4Idx n) L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) := by
      refine Module.Basis.mk
        (v := fun t => ⟨MvPolynomial.monomial (deg4ToExp n t) (1 : L), by
          intro e he
          rw [MvPolynomial.coeff_monomial] at he
          split_ifs at he with h
          · subst h; exact deg4ToExp_weight n t
          · exact absurd rfl he⟩) ?_ ?_
      · rw [linearIndependent_iff']
        intro s g hsum i hi
        have h0 := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin 4) L n =>
          p.1.coeff (deg4ToExp n i)) hsum
        rw [Submodule.coe_sum, MvPolynomial.coeff_sum, ZeroMemClass.coe_zero,
            MvPolynomial.coeff_zero] at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa [SetLike.val_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using h0
        · intro j _ hji
          have hne : deg4ToExp n j ≠ deg4ToExp n i := fun h => hji (deg4ToExp_injective n h)
          simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd hi h
      · intro ⟨p, hp⟩ _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun t => p.coeff (deg4ToExp n t), ?_⟩
        apply Subtype.ext
        rw [Submodule.coe_sum]
        ext e
        rw [MvPolynomial.coeff_sum]
        by_cases he : Finsupp.weight 1 e = n
        · have he_sum : e 0 + e 1 + e 2 + e 3 = n := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
                Fin.sum_univ_four] at he
            simpa using he
          have hmem : (e 0, e 1, e 2) ∈ deg4Idx n := by
            unfold deg4Idx
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            refine ⟨((e 0, e 1), e 2), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩ <;> dsimp only <;> omega
          let t0 : deg4Idx n := ⟨(e 0, e 1, e 2), hmem⟩
          have ht0 : deg4ToExp n t0 = e := by
            ext k; fin_cases k <;>
              simp [deg4ToExp, t0, show n - e 0 - e 1 - e 2 = e 3 by omega]
          rw [Finset.sum_eq_single t0]
          · simp [MvPolynomial.coeff_monomial, ht0]
          · intro j _ hjt
            have hne : deg4ToExp n j ≠ e := fun h => hjt (deg4ToExp_injective n (h.trans ht0.symm))
            simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
          · simp
        · rw [Finset.sum_eq_zero]
          · by_contra hne
            exact he (hp (Ne.symm hne))
          · intro j _
            have hne : deg4ToExp n j ≠ e := fun h => he (h ▸ deg4ToExp_weight n j)
            simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
    have : FiniteDimensional L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) :=
      Module.Finite.of_basis b
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe, card_deg4Idx]
  · have hsub : homogSubZ L m = ⊥ := by simp [homogSubZ, hm]
    have hbin : binom4 m = 0 := by simp [binom4, hm]
    rw [hsub, hbin]
    simp

/-- Explicit linear equivalence `(P.prod Q) ≃ₗ[L] (P × Q)` for submodules `P, Q`. -/
def submoduleProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module L M₁] [Module L M₂] (P : Submodule L M₁) (Q : Submodule L M₂) :
    (P.prod Q) ≃ₗ[L] (P × Q) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun pq := ⟨(pq.1.1, pq.2.1), ⟨pq.1.2, pq.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of every `koszulGradeSub ds m q` over a field `L`. -/
lemma finiteDimensional_koszulGradeSub (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ) :
    letI := koszulLModule (ds.map Prod.fst) q
    FiniteDimensional L (koszulGradeSub ds m q) := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero =>
      change FiniteDimensional L (homogSubZ L m)
      by_cases hm : 0 ≤ m
      · have hsub : homogSubZ L m = MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat := by
          simp [homogSubZ, hm]
        rw [hsub]
        have hfin : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat) =
            (m.toNat + 3).choose 3 := by
          have := finrank_homogSubZ (L := L) m
          rw [hsub] at this
          simp only [binom4, hm, ↓reduceIte] at this
          exact Int.ofNat.inj this
        have hne : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat) ≠ 0 := by
          rw [hfin]; exact Nat.choose_ne_zero (by omega)
        exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
      · have hsub : homogSubZ L m = ⊥ := by simp [homogSubZ, hm]
        rw [hsub]
        exact inferInstance
    | succ _ =>
      change FiniteDimensional L (⊤ : Submodule L PUnit)
      exact inferInstance
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0
    | succ q' =>
      let _ := koszulLModule (tl.map Prod.fst) (q' + 1)
      let _ := koszulLModule (tl.map Prod.fst) q'
      have := ih (m - d) (q' + 1)
      have := ih m q'
      exact (submoduleProdEquiv (koszulGradeSub tl (m - d) (q' + 1)) (koszulGradeSub tl m q')).symm.finiteDimensional

/-- Alternating Euler characteristic `∑_{q=0}^L (-1)^{L-q} dim_L (koszulGradeSub ds m q)`. -/
def koszulEuler (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) : ℤ :=
  ∑ q ∈ Finset.range (ds.length + 1),
    (-1 : ℤ) ^ (ds.length - q) *
      (@Module.finrank L (koszulGradeSub ds m q) _ _ (by
        letI := koszulLModule (ds.map Prod.fst) q; exact inferInstance) : ℤ)

lemma koszulEuler_nil (m : ℤ) : koszulEuler (L := L) [] m = binom4 m := by
  simp only [koszulEuler, List.length_nil, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, one_mul]
  exact finrank_homogSubZ m

lemma koszulEuler_cons (g : MvPolynomial (Fin 4) L) (d : ℕ)
    (tl : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) :
    koszulEuler (L := L) ((g, d) :: tl) m =
      koszulEuler (L := L) tl m - koszulEuler (L := L) tl (m - d) := by
  unfold koszulEuler
  set k := tl.length
  have hlen : ((g, d) :: tl).length = k + 1 := rfl
  rw [hlen, Finset.sum_range_succ']
  -- Term `q = 0` gives `(-1)^{k+1} * dim(tl, m - d, 0)`.
  -- Terms `q = q' + 1` (`q' ∈ range (k + 1)`) split into `dim(tl, m - d, q' + 1) + dim(tl, m, q')`!
  have hsplit : ∀ q' ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k + 1 - (q' + 1)) *
        (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) _ _
          (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) (q' + 1); exact inferInstance) : ℤ) =
      (-1 : ℤ) ^ (k - q') *
        (@Module.finrank L (koszulGradeSub tl m q') _ _
          (by letI := koszulLModule (tl.map Prod.fst) q'; exact inferInstance) : ℤ) +
      (-1 : ℤ) ^ (k - q') *
        (@Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) _ _
          (by letI := koszulLModule (tl.map Prod.fst) (q' + 1); exact inferInstance) : ℤ) := by
    intro q' _
    let := koszulLModule (tl.map Prod.fst) (q' + 1)
    let := koszulLModule (tl.map Prod.fst) q'
    have := finiteDimensional_koszulGradeSub (L := L) tl (m - d) (q' + 1)
    have := finiteDimensional_koszulGradeSub (L := L) tl m q'
    have hfr : Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) =
        Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) +
        Module.finrank L (koszulGradeSub tl m q') := by
      have he := (submoduleProdEquiv (koszulGradeSub tl (m - d) (q' + 1)) (koszulGradeSub tl m q')).finrank_eq
      exact he.trans (Module.finrank_prod)
    rw [show k + 1 - (q' + 1) = k - q' by omega]
    change (-1 : ℤ) ^ (k - q') * (Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) : ℤ) = _
    rw [hfr, Nat.cast_add, mul_add, add_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Simplify the second sum + `q = 0` term to `- ∑_{q ∈ range (k+1)} (-1)^{k - q} dim(tl, m - d, q)`:
  have htop0 : @Module.finrank L (koszulGradeSub tl (m - d) (k + 1)) _ _
      (by letI := koszulLModule (tl.map Prod.fst) (k + 1); exact inferInstance) = 0 := by
    let := koszulLModule (tl.map Prod.fst) (k + 1)
    have hsub := koszulObj_subsingleton_of_gt (tl.map Prod.fst) (k + 1) (by simp [k])
    have : Subsingleton (koszulGradeSub tl (m - d) (k + 1)) :=
      ⟨fun a b => Subtype.ext (hsub.elim a.1 b.1)⟩
    exact Module.finrank_zero_of_subsingleton
  have hsum2 :
      (∑ q' ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - q') *
          (@Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) _ _
            (by letI := koszulLModule (tl.map Prod.fst) (q' + 1); exact inferInstance) : ℤ)) +
      (-1 : ℤ) ^ (k + 1 - 0) *
        (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m 0) _ _
          (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) 0; exact inferInstance) : ℤ) =
      -(∑ q ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - q) *
          (@Module.finrank L (koszulGradeSub tl (m - d) q) _ _
            (by letI := koszulLModule (tl.map Prod.fst) q; exact inferInstance) : ℤ)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, htop0, Nat.cast_zero, add_zero]
    rw [Finset.sum_range_succ' (fun q => (-1 : ℤ) ^ (k - q) * _)]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun q' hq' => ?_
      have hlt : q' < k := Finset.mem_range.mp hq'
      have hpow : (-1 : ℤ) ^ (k - q') = -((-1 : ℤ) ^ (k - (q' + 1))) := by
        rw [show k - q' = (k - (q' + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow, neg_mul]
    · rw [Nat.sub_zero, Nat.sub_zero, pow_succ]
      have hfr0 :
          (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m 0) _ _
            (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) 0; exact inferInstance)) =
          (@Module.finrank L (koszulGradeSub tl (m - d) 0) _ _
            (by letI := koszulLModule (tl.map Prod.fst) 0; exact inferInstance)) := by
        let := koszulLModule (tl.map Prod.fst) 0
        exact LinearEquiv.finrank_eq
          { toFun := fun x => ⟨x.1, x.2⟩
            invFun := fun x => ⟨x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      rw [hfr0]
      ring
  rw [add_assoc, hsum2, ← sub_eq_add_neg]

/-- Backward difference operator `(Δ_d F)(m) = F(m) - F(m - d)`. -/
def diffOp (d : ℕ) (F : ℤ → ℤ) (m : ℤ) : ℤ := F m - F (m - d)

lemma diffOp_comm (a b : ℕ) (F : ℤ → ℤ) (m : ℤ) :
    diffOp a (diffOp b F) m = diffOp b (diffOp a F) m := by
  unfold diffOp
  have h : m - (a : ℤ) - b = m - b - a := by ring
  rw [h]; ring

lemma diffOp_eq_sum_diff1 (d : ℕ) (F : ℤ → ℤ) (m : ℤ) :
    diffOp d F m = ∑ k ∈ Finset.range d, diffOp 1 F (m - k) := by
  induction d with
  | zero => simp [diffOp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold diffOp
    push_cast
    have hsub : m - (k : ℤ) - 1 = m - ((k : ℤ) + 1) := by ring
    rw [hsub]; ring

/-- Four-fold backward difference `Δ_{d_0} Δ_{d_1} Δ_{d_2} Δ_{d_3} binom4 m` equals the exact
number of 4-tuples `(k_0, k_1, k_2, k_3)` with `0 ≤ k_i < d_i` and `k_0 + k_1 + k_2 + k_3 = m`! -/
lemma diffOp_four_binom4 (d : Fin 4 → ℕ) (m : ℤ) :
    diffOp (d 0) (diffOp (d 1) (diffOp (d 2) (diffOp (d 3) binom4))) m =
      ∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if m = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0 := by
  let b3 : ℤ → ℤ := fun t => if 0 ≤ t then ((t.toNat + 2).choose 2 : ℤ) else 0
  let b2 : ℤ → ℤ := fun t => if 0 ≤ t then ((t.toNat + 1).choose 1 : ℤ) else 0
  let b1 : ℤ → ℤ := fun t => if 0 ≤ t then 1 else 0
  let b0 : ℤ → ℤ := fun t => if t = 0 then 1 else 0
  have hd4 : ∀ t : ℤ, diffOp 1 binom4 t = b3 t := fun t => by
    unfold diffOp binom4 b3
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]
        have hch := Nat.choose_succ_succ ((t - 1).toNat + 3) 2
        have hch' : ((t - 1).toNat + 1 + 3).choose 3 =
            ((t - 1).toNat + 3).choose 2 + ((t - 1).toNat + 3).choose 3 := by
          simpa [Nat.add_assoc] using hch
        have h2 : (t - 1).toNat + 3 = (t - 1).toNat + 1 + 2 := by omega
        rw [hch', h2]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd3 : ∀ t : ℤ, diffOp 1 b3 t = b2 t := fun t => by
    unfold diffOp b3 b2
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]
        have hch := Nat.choose_succ_succ ((t - 1).toNat + 2) 1
        have hch' : ((t - 1).toNat + 1 + 2).choose 2 =
            ((t - 1).toNat + 2).choose 1 + ((t - 1).toNat + 2).choose 2 := by
          simpa [Nat.add_assoc] using hch
        have h2 : (t - 1).toNat + 2 = (t - 1).toNat + 1 + 1 := by omega
        rw [hch', h2]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd2 : ∀ t : ℤ, diffOp 1 b2 t = b1 t := fun t => by
    unfold diffOp b2 b1
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte, Nat.choose_one_right]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd1 : ∀ t : ℤ, diffOp 1 b1 t = b0 t := fun t => by
    unfold diffOp b1 b0
    rw [Nat.cast_one]
    by_cases ht : t = 0
    · subst ht; norm_num
    · by_cases h0 : 0 ≤ t
      · have h1 : 0 ≤ t - 1 := by omega
        simp only [ht, h0, h1, ↓reduceIte, sub_self]
      · have h1 : ¬ (0 ≤ t - 1) := by omega
        simp only [ht, h0, h1, ↓reduceIte, sub_self]
  -- Peel `diffOp (d 0)`, `diffOp (d 1)`, `diffOp (d 2)`, `diffOp (d 3)` from outside in!
  have hpeel : ∀ (k : ℕ) (G H : ℤ → ℤ), (∀ u, diffOp 1 G u = H u) →
      ∀ t, diffOp k G t = ∑ i ∈ Finset.range k, H (t - i) := fun k G H hGH t => by
    rw [diffOp_eq_sum_diff1]; exact Finset.sum_congr rfl fun i _ => hGH (t - i)
  have hcomm_eq : ∀ (k : ℕ) (G H : ℤ → ℤ), (∀ u, diffOp 1 G u = H u) →
      ∀ t, diffOp 1 (diffOp k G) t = diffOp k H t := fun k G H hGH t => by
    rw [diffOp_comm]
    change diffOp 1 G t - diffOp 1 G (t - k) = H t - H (t - k)
    rw [hGH, hGH]
  have hstep3 := hcomm_eq (d 3) binom4 b3 hd4
  have hstep2 := hcomm_eq (d 2) _ _ hstep3
  have hstep1 := hcomm_eq (d 1) _ _ hstep2
  have hstep2' := hcomm_eq (d 3) b3 b2 hd3
  have hstep1' := hcomm_eq (d 2) _ _ hstep2'
  have hstep1'' := hcomm_eq (d 3) b2 b1 hd2
  rw [hpeel (d 0) _ _ hstep1 m]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  rw [hpeel (d 1) _ _ hstep1' (m - k0)]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [hpeel (d 2) _ _ hstep1'' (m - k0 - k1)]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [hpeel (d 3) _ _ hd1 (m - k0 - k1 - k2)]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  simp only [b0]
  have hcond : (m - (k0 : ℤ) - k1 - k2 - k3 = 0) ↔ (m = (k0 : ℤ) + k1 + k2 + k3) := by
    constructor <;> intro h <;> linarith
  simp only [hcond]

/-- Homogeneous degree-`n` quotient `S_n / (I ∩ S_n)` for an ideal `I ⊆ L[X_0, X_1, X_2, X_3]`. -/
abbrev GradedQuot (L : Type u) [Field L] (I : Ideal (MvPolynomial (Fin 4) L)) (n : ℕ) : Type u :=
  (MvPolynomial.homogeneousSubmodule (Fin 4) L n) ⧸
    (I.restrictScalars L |>.comap (MvPolynomial.homogeneousSubmodule (Fin 4) L n).subtype)

/-- **Exact Graded Dimension Formula for Complete-Intersection Homogeneous Ideals:**
For `f : Fin 4 → L[X_0, X_1, X_2, X_3]` homogeneous of positive degrees `d : Fin 4 → ℕ` with
`∀ j, X_j^D ∈ (f)`, the dimension of the degree-`n` quotient `(S / (f))_n` equals the number of
4-tuples `(k_0, k_1, k_2, k_3) ∈ ∏ [0, d_i)` summing to `n`! -/
theorem finrank_gradedQuot_eq_sum (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
    (n : ℕ) :
    (Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) : ℤ) =
      ∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if (n : ℤ) = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0 := by
  let ds : List (MvPolynomial (Fin 4) L × ℕ) := [(f 0, d 0), (f 1, d 1), (f 2, d 2), (f 3, d 3)]
  let fs : List (MvPolynomial (Fin 4) L) := [f 0, f 1, f 2, f 3]
  have hfs : ds.map Prod.fst = fs := rfl
  have hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2 := by
    rintro gd hgd
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hgd
    rcases hgd with rfl | rfl | rfl | rfl
    · exact hf 0
    · exact hf 1
    · exact hf 2
    · exact hf 3
  -- Define the 4 restricted differentials `d_q : V_q →ₗ[L] V_{q+1}` on `V_q := koszulGradeSub ds n q`!
  let m0 := koszulLModule fs 0; let m1 := koszulLModule fs 1
  let m2 := koszulLModule fs 2; let m3 := koszulLModule fs 3; let m4 := koszulLModule fs 4
  have := finiteDimensional_koszulGradeSub (L := L) ds n 0
  have := finiteDimensional_koszulGradeSub (L := L) ds n 1
  have := finiteDimensional_koszulGradeSub (L := L) ds n 2
  have := finiteDimensional_koszulGradeSub (L := L) ds n 3
  have := finiteDimensional_koszulGradeSub (L := L) ds n 4
  let dL : ∀ q : ℕ,
      letI := koszulLModule fs q
      letI := koszulLModule fs (q + 1)
      koszulGradeSub ds n q →ₗ[L] koszulGradeSub ds n (q + 1) := fun q =>
    letI := koszulLModule fs q
    letI := koszulLModule fs (q + 1)
    { toFun := fun x => ⟨koszulD fs (MvPolynomial (Fin 4) L) q x.1, koszulD_mem_gradeSub ds hds n q x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        let := koszulLModule (ds.map Prod.fst) q
        let := koszulLModule (ds.map Prod.fst) (q + 1)
        have hsmul : ∀ (ls : List (MvPolynomial (Fin 4) L)) (r : ℕ)
            (y : KoszulObj ls (MvPolynomial (Fin 4) L) r),
            letI := koszulLModule ls r
            c • y = (MvPolynomial.C c : MvPolynomial (Fin 4) L) • y := by
          intro ls; induction ls with
          | nil =>
            intro r y; cases r with
            | zero => exact MvPolynomial.smul_eq_C_mul y c
            | succ _ => rfl
          | cons _ _ ih =>
            intro r y; cases r with
            | zero => exact ih 0 y
            | succ r' => exact Prod.ext (ih (r' + 1) y.1) (ih r' y.2)
        have h1 := hsmul (ds.map Prod.fst) q x.1
        have h2 := hsmul (ds.map Prod.fst) (q + 1) (koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x.1)
        change koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q (c • x.1) =
          c • koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x.1
        rw [h1, h2, map_smul]) }
  -- Exactness of `dL 0, dL 1, dL 2, dL 3` via `koszul_exact_of_powers_mem` + `koszulGradeProj`!
  obtain ⟨hex0, hex1, hex2, hex3⟩ := koszul_exact_of_powers_mem f D hpow
  have hker0 : LinearMap.ker (dL 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    exact Subtype.ext (hex0 x.1 (congrArg Subtype.val hx))
  have hker1 : LinearMap.ker (dL 1) = LinearMap.range (dL 0) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex1 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 0 y, koszulGradeProj_mem ds n 0 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 0 (koszulGradeProj ds n 0 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 0 y]
      change koszulGradeProj ds n 1 (koszulD [f 0, f 1, f 2, f 3] _ 0 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 1 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 0 y.1)
  have hker2 : LinearMap.ker (dL 2) = LinearMap.range (dL 1) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex2 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 1 y, koszulGradeProj_mem ds n 1 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 1 (koszulGradeProj ds n 1 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 1 y]
      change koszulGradeProj ds n 2 (koszulD [f 0, f 1, f 2, f 3] _ 1 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 2 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 1 y.1)
  have hker3 : LinearMap.ker (dL 3) = LinearMap.range (dL 2) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex3 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 2 y, koszulGradeProj_mem ds n 2 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 2 (koszulGradeProj ds n 2 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 2 y]
      change koszulGradeProj ds n 3 (koszulD [f 0, f 1, f 2, f 3] _ 2 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 3 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 2 y.1)
  -- Identify `koszulGradeSub ds n 4 ⧸ range (dL 3) ≃ₗ[L] GradedQuot L (Ideal.span (Set.range f)) n`!
  have hs3 : Subsingleton (KoszulObj [f 1, f 2, f 3] (MvPolynomial (Fin 4) L) 4) :=
    koszulObj_subsingleton_of_gt [f 1, f 2, f 3] 4 (by simp)
  have hs2 : Subsingleton (KoszulObj [f 2, f 3] (MvPolynomial (Fin 4) L) 3) :=
    koszulObj_subsingleton_of_gt [f 2, f 3] 3 (by simp)
  have hs1 : Subsingleton (KoszulObj [f 3] (MvPolynomial (Fin 4) L) 2) :=
    koszulObj_subsingleton_of_gt [f 3] 2 (by simp)
  have hs0 : Subsingleton (KoszulObj [] (MvPolynomial (Fin 4) L) 1) :=
    koszulObj_subsingleton_of_gt [] 1 (by simp)
  let topEquiv : koszulGradeSub ds n 4 ≃ₗ[L] MvPolynomial.homogeneousSubmodule (Fin 4) L n :=
    { toFun := fun x =>
        let p : MvPolynomial (Fin 4) L := x.1.2.2.2.2
        ⟨p, by
          have hx : p ∈ homogSubZ L (n : ℤ) := x.2.2.2.2.2
          simpa [homogSubZ] using hx⟩
      invFun := fun p =>
        ⟨(0, (0, (0, (0, p.1)))),
         ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _,
          by change p.1 ∈ homogSubZ L (n : ℤ); simp [homogSubZ]⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext (hs3.elim _ _)
        (Prod.ext (hs2.elim _ _) (Prod.ext (hs1.elim _ _) (Prod.ext (hs0.elim _ _) rfl))))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange_eq : Submodule.map topEquiv.toLinearMap (LinearMap.range (dL 3)) =
      ((Ideal.span (Set.range f)).restrictScalars L).comap
        (MvPolynomial.homogeneousSubmodule (Fin 4) L n).subtype := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      -- `topEquiv (dL 3 y) = f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) ∈ Ideal.span (Set.range f)`!
      let a0 : MvPolynomial (Fin 4) L := y.1.1.2.2.2
      let a1 : MvPolynomial (Fin 4) L := y.1.2.1.2.2
      let a2 : MvPolynomial (Fin 4) L := y.1.2.2.1.2
      let a3 : MvPolynomial (Fin 4) L := y.1.2.2.2
      change f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) ∈ Ideal.span (Set.range f)
      have hmem : ∀ i : Fin 4, f i ∈ Ideal.span (Set.range f) := fun i =>
        Ideal.subset_span ⟨i, rfl⟩
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 0))
        (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 1))
          (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 2)) (Ideal.mul_mem_right _ _ (hmem 3))))
    · intro hp
      -- Write `p.1 = ∑ i : Fin 4, c_i * f_i` and project each `c_i` to degree `n - d i`!
      rw [Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      have hsum_eq : f 0 * homogProjZ L (n - d 0) (c 0) +
          f 1 * homogProjZ L (n - d 1) (c 1) +
          f 2 * homogProjZ L (n - d 2) (c 2) +
          f 3 * homogProjZ L (n - d 3) (c 3) = p.1 := by
        have hproj := congrArg (homogProjZ L (n : ℤ)) hc
        rw [Fin.sum_univ_four, map_add, map_add, map_add,
            mul_comm (c 0), mul_comm (c 1), mul_comm (c 2), mul_comm (c 3),
            homogProjZ_mul_homogeneous (hf 0), homogProjZ_mul_homogeneous (hf 1),
            homogProjZ_mul_homogeneous (hf 2), homogProjZ_mul_homogeneous (hf 3)] at hproj
        rw [homogProjZ_of_mem (m := (n : ℤ)) (by simp [homogSubZ])] at hproj
        exact hproj
      let a0 : MvPolynomial (Fin 4) L := homogProjZ L (n - d 0) (c 0)
      let a1 : MvPolynomial (Fin 4) L := -(homogProjZ L (n - d 1) (c 1))
      let a2 : MvPolynomial (Fin 4) L := homogProjZ L (n - d 2) (c 2)
      let a3 : MvPolynomial (Fin 4) L := -(homogProjZ L (n - d 3) (c 3))
      let y : koszulGradeSub ds n 3 :=
        ⟨((0, (0, (0, a0))), ((0, (0, a1)), ((0, a2), a3))),
         ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, homogProjZ_mem _ _⟩,
          ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.neg_mem _ (homogProjZ_mem _ _)⟩,
           ⟨⟨Submodule.zero_mem _, homogProjZ_mem _ _⟩, Submodule.neg_mem _ (homogProjZ_mem _ _)⟩⟩⟩⟩
      refine ⟨dL 3 y, ⟨y, rfl⟩, Subtype.ext ?_⟩
      change f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) = p.1
      dsimp only [a0, a1, a2, a3]
      rw [← hsum_eq]; ring
  have hquot_finrank :
      Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) =
        Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) := by
    let φ : (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) →ₗ[L]
        GradedQuot L (Ideal.span (Set.range f)) n :=
      Submodule.mapQ (LinearMap.range (dL 3)) _ topEquiv.toLinearMap
        (by rw [← Submodule.map_le_iff_le_comap, hrange_eq])
    let eQ : (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) ≃ₗ[L]
        GradedQuot L (Ideal.span (Set.range f)) n :=
      LinearEquiv.ofBijective φ ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        induction q using Submodule.Quotient.induction_on with | H x =>
        change Submodule.Quotient.mk (topEquiv x) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero, ← hrange_eq, Submodule.mem_map] at hq
        obtain ⟨y, hy, hyx⟩ := hq
        have hxy : x = y := topEquiv.injective hyx.symm
        rw [hxy, Submodule.Quotient.mk_eq_zero]; exact hy,
        fun q => by
          induction q using Submodule.Quotient.induction_on with | H p =>
          refine ⟨Submodule.Quotient.mk (topEquiv.symm p), ?_⟩
          change Submodule.Quotient.mk (topEquiv (topEquiv.symm p)) = Submodule.Quotient.mk p
          rw [topEquiv.apply_symm_apply]⟩
    exact eQ.finrank_eq.symm
  -- Apply Rank-Nullity across the 5-term exact sequence!
  have hr0 := LinearMap.finrank_range_add_finrank_ker (dL 0)
  have hr1 := LinearMap.finrank_range_add_finrank_ker (dL 1)
  have hr2 := LinearMap.finrank_range_add_finrank_ker (dL 2)
  have hr3 := LinearMap.finrank_range_add_finrank_ker (dL 3)
  have hq4 : Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) +
      Module.finrank L (LinearMap.range (dL 3)) = Module.finrank L (koszulGradeSub ds n 4) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (dL 3))
  rw [hker0, finrank_bot, add_zero] at hr0
  rw [hker1] at hr1
  rw [hker2] at hr2
  rw [hker3] at hr3
  have halt : (Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) : ℤ) =
      koszulEuler (L := L) ds n := by
    rw [hquot_finrank]
    have heul : koszulEuler (L := L) ds n =
        (Module.finrank L (koszulGradeSub ds n 4) : ℤ) -
        (Module.finrank L (koszulGradeSub ds n 3) : ℤ) +
        (Module.finrank L (koszulGradeSub ds n 2) : ℤ) -
        (Module.finrank L (koszulGradeSub ds n 1) : ℤ) +
        (Module.finrank L (koszulGradeSub ds n 0) : ℤ) := by
      unfold koszulEuler
      change ∑ q ∈ Finset.range 5, (-1 : ℤ) ^ (4 - q) * _ = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    have h0 : (Module.finrank L (LinearMap.range (dL 0)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 0) : ℤ) := by exact_mod_cast hr0
    have h1 : (Module.finrank L (LinearMap.range (dL 1)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 0)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 1) : ℤ) := by exact_mod_cast hr1
    have h2 : (Module.finrank L (LinearMap.range (dL 2)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 1)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 2) : ℤ) := by exact_mod_cast hr2
    have h3 : (Module.finrank L (LinearMap.range (dL 3)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 2)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 3) : ℤ) := by exact_mod_cast hr3
    have h4 : (Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 3)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 4) : ℤ) := by exact_mod_cast hq4
    rw [heul]
    linarith
  rw [halt]
  -- Evaluate `koszulEuler ds n` via 4 applications of `koszulEuler_cons` + `diffOp_four_binom4`!
  have hcons4 : koszulEuler (L := L) ds n =
      diffOp (d 0) (diffOp (d 1) (diffOp (d 2) (diffOp (d 3) binom4))) n := by
    change koszulEuler (L := L) ((f 0, d 0) :: (f 1, d 1) :: (f 2, d 2) :: (f 3, d 3) :: []) n = _
    simp only [koszulEuler_cons, koszulEuler_nil, diffOp]
  rw [hcons4, diffOp_four_binom4]

/-- **Vanishing Above Socle Degree (`n > ∑(d_i - 1)`):**
Over any field `L`, every homogeneous polynomial of degree `n > ∑ (d_i - 1)` belongs to `(f)`! -/
theorem homogeneous_mem_ideal_of_gt_socle (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hd : ∀ i : Fin 4, 0 < d i) (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
    {n : ℕ} (hn : (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1) < n)
    {P : MvPolynomial (Fin 4) L} (hP : P.IsHomogeneous n) :
    P ∈ Ideal.span (Set.range f) := by
  have hfr0 : Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) = 0 := by
    have h := finrank_gradedQuot_eq_sum f d hf D hpow n
    have hsum0 : (∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if (n : ℤ) = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k0 hk0 => Finset.sum_eq_zero fun k1 hk1 =>
        Finset.sum_eq_zero fun k2 hk2 => Finset.sum_eq_zero fun k3 hk3 => ?_
      rw [Finset.mem_range] at hk0 hk1 hk2 hk3
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
      rw [ite_eq_right_iff.mpr (by omega)]
    rw [hsum0] at h
    exact Int.ofNat.inj h
  have : FiniteDimensional L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) := by
    have h := finrank_homogSubZ (L := L) n
    unfold homogSubZ binom4 at h
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h
    have hfr : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) = (n + 3).choose 3 :=
      Int.ofNat.inj h
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.choose_pos (by omega))
  have hsub : Subsingleton (GradedQuot L (Ideal.span (Set.range f)) n) :=
    Module.finrank_zero_iff.mp hfr0
  have hq0 : (Submodule.Quotient.mk (⟨P, hP⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) L n) :
      GradedQuot L (Ideal.span (Set.range f)) n) = 0 := hsub.elim _ _
  rwa [Submodule.Quotient.mk_eq_zero] at hq0

end GradedHilbertProof

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.GradedHilbertProp.{u} where
  homogeneous_mem_ideal_of_gt_socle := @FptResidueLaw.homogeneous_mem_ideal_of_gt_socle.{u}
