-- Prove2me | solution 1 for ChainMapHierarchy.lemma_V_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:51:09.479707+00:00
-- url     : https://prove2.me/submissions/55ddbdf3-31a3-4df3-abe6-0b63ad5cd385

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_c2cd4167

/-- The components of `Δ`, with clean argument types. -/
def Dd (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2) (α β γ : C.ι) :
    ZMod 2 := Δ ((α, β), γ)

/-- The boundary matrix entries, as a plain function. -/
def Bd (C : F2Complex) (x y : C.ι) : ZMod 2 := C.bd x y

lemma sum_pair_ite {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [AddCommMonoid M] (a : A) (b : B) (F : A × B → M) :
    ∑ x : A × B, (if a = x.1 ∧ b = x.2 then F x else 0) = F (a, b) := by
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · rintro x _ hx
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hx (Prod.ext h1.symm h2.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

section sums
variable {ι R : Type*} [Fintype ι] [CommRing R]

lemma S1 (c : ι → R) (D : ι → ι → ι → R) (a b : ι → R) :
    ∑ y, c y * ∑ α, ∑ β, D α β y * (a α * b β) =
      ∑ α, ∑ β, a α * b β * ∑ y, c y * D α β y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro α _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro β _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma S2 (M : ι → ι → R) (D : ι → ι → R) (a b : ι → R) :
    ∑ α', ∑ β, D α' β * ((∑ α, M α α' * a α) * b β) =
      ∑ α, ∑ β, a α * b β * ∑ α', M α α' * D α' β := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ α', (∑ β, ∑ α, D α' β * (M α α' * a α * b β)) =
      ∑ α, ∑ β, D α' β * (M α α' * a α * b β) := fun α' => Finset.sum_comm
  simp only [e1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro α _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro β _
  apply Finset.sum_congr rfl; intro α' _
  ring

lemma S3 (M : ι → ι → R) (D : ι → ι → R) (a b : ι → R) :
    ∑ α, ∑ β', D α β' * (a α * ∑ β, M β β' * b β) =
      ∑ α, ∑ β, a α * b β * ∑ β', M β β' * D α β' := by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro α _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro β _
  apply Finset.sum_congr rfl; intro β' _
  ring

end sums

lemma bd_entry (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (α β γ : C.ι) :
    (ihom (tensor C.dual C.dual) C.dual).bdMap Δ ((α, β), γ) =
      ∑ p : (C.ι × C.ι) × C.ι,
        ((∑ y' : C.ι, Bd C y' γ * (if (α, β) = p.1 ∧ y' = p.2 then 1 else 0)) +
          ∑ x' : C.ι × C.ι, (if x' = p.1 ∧ γ = p.2 then 1 else 0) *
            ((if x'.2 = β then Bd C α x'.1 else 0) + (if x'.1 = α then Bd C β x'.2 else 0))) *
        Dd C Δ p.1.1 p.1.2 p.2 := rfl

lemma cyc (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (hker : (ihom (tensor C.dual C.dual) C.dual).bdMap Δ = 0) (α β γ : C.ι) :
    ∑ y, Bd C y γ * Dd C Δ α β y + (∑ α', Bd C α α' * Dd C Δ α' β γ +
      ∑ β', Bd C β β' * Dd C Δ α β' γ) = 0 := by
  have h := congrFun hker (((α, β), γ) : (ihom (tensor C.dual C.dual) C.dual).ι)
  have e := bd_entry C Δ α β γ
  have h2 := e.symm.trans h
  refine Eq.trans ?_ h2
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, one_mul]
  have hA : (∑ x : (C.ι × C.ι) × C.ι, ∑ x_1 : C.ι,
      if (α, β) = x.1 ∧ x_1 = x.2 then Bd C x_1 γ * Dd C Δ x.1.1 x.1.2 x.2 else 0) =
      ∑ y, Bd C y γ * Dd C Δ α β y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    exact sum_pair_ite (α, β) y (fun x => Bd C y γ * Dd C Δ x.1.1 x.1.2 x.2)
  have hB : (∑ x : (C.ι × C.ι) × C.ι, ∑ x_1 : C.ι × C.ι,
      if x_1 = x.1 ∧ γ = x.2 then
        (if x_1.2 = β then Bd C α x_1.1 * Dd C Δ x.1.1 x.1.2 x.2 else 0) +
          (if x_1.1 = α then Bd C β x_1.2 * Dd C Δ x.1.1 x.1.2 x.2 else 0)
      else 0) =
      ∑ α', Bd C α α' * Dd C Δ α' β γ + ∑ β', Bd C β β' * Dd C Δ α β' γ := by
    rw [Finset.sum_comm]
    have e2 : ∀ x_1 : C.ι × C.ι, (∑ x : (C.ι × C.ι) × C.ι,
        if x_1 = x.1 ∧ γ = x.2 then
          (if x_1.2 = β then Bd C α x_1.1 * Dd C Δ x.1.1 x.1.2 x.2 else 0) +
            (if x_1.1 = α then Bd C β x_1.2 * Dd C Δ x.1.1 x.1.2 x.2 else 0)
        else 0) =
        (if x_1.2 = β then Bd C α x_1.1 * Dd C Δ x_1.1 x_1.2 γ else 0) +
            (if x_1.1 = α then Bd C β x_1.2 * Dd C Δ x_1.1 x_1.2 γ else 0) := by
      intro x_1
      exact sum_pair_ite x_1 γ (fun x =>
        (if x_1.2 = β then Bd C α x_1.1 * Dd C Δ x.1.1 x.1.2 x.2 else 0) +
            (if x_1.1 = α then Bd C β x_1.2 * Dd C Δ x.1.1 x.1.2 x.2 else 0))
    rw [Finset.sum_congr rfl (fun x_1 _ => e2 x_1)]
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · apply Finset.sum_congr rfl; intro α' _
      rw [Finset.sum_ite_eq']
      simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      simp
  rw [hA, hB]

lemma cupDelta_apply (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (a b : C.ι → ZMod 2) (γ : C.ι) :
    cupDelta C Δ a b γ = ∑ α, ∑ β, Dd C Δ α β γ * (a α * b β) := by
  show ∑ ab : C.ι × C.ι, Dd C Δ ab.1 ab.2 γ * (a ab.1 * b ab.2) = _
  rw [Fintype.sum_prod_type]

lemma cobd_apply (C : F2Complex) (v : C.ι → ZMod 2) (x : C.ι) :
    C.cobdMap v x = ∑ y, Bd C y x * v y := rfl

lemma basis_apply (C : F2Complex) (x y : C.ι) :
    C.basisVec x y = if y = x then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

lemma mul_basis (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (xp xq γ : C.ι) :
    cupDelta C Δ (C.basisVec xp) (C.basisVec xq) γ = Dd C Δ xp xq γ := by
  rw [cupDelta_apply]
  simp only [basis_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single xp]
  · rw [Finset.sum_eq_single xq]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

end P2M_c2cd4167

open P2M_c2cd4167

theorem solution (C : F2Complex) (hC : C.IsChainComplex)
    (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (hΔ : Δ ∈ (ihom (tensor C.dual C.dual) C.dual).cycles 0) :
    ∃ P : CupProduct C, (∀ a b, P.mul a b = cupDelta C Δ a b) ∧
      (∀ (p q : ℤ) (w : ℕ),
        (∀ γ : C.ι, C.deg γ = p + q → (Finset.univ.filter fun ab : C.ι × C.ι =>
          C.deg ab.1 = p ∧ C.deg ab.2 = q ∧ Δ (ab, γ) ≠ 0).card ≤ w) →
        (∀ α β : C.ι, C.deg α = p → C.deg β = q →
          (Finset.univ.filter fun γ : C.ι => Δ ((α, β), γ) ≠ 0).card ≤ w) →
        OutputSparse P.toCochainProduct p q w) ∧
      (∀ (p q : ℤ) (w : ℕ),
        (∀ α : C.ι, C.deg α = p → (Finset.univ.filter fun β : C.ι =>
          C.deg β = q ∧ ∃ γ : C.ι, Δ ((α, β), γ) ≠ 0).card ≤ w) →
        (∀ β : C.ι, C.deg β = q → (Finset.univ.filter fun α : C.ι =>
          C.deg α = p ∧ ∃ γ : C.ι, Δ ((α, β), γ) ≠ 0).card ≤ w) →
        InputSparse P.toCochainProduct p q w) := by
  obtain ⟨hdeg, hker⟩ := Submodule.mem_inf.mp hΔ
  have hker' : (ihom (tensor C.dual C.dual) C.dual).bdMap Δ = 0 := LinearMap.mem_ker.mp hker
  have hdeg' : ∀ α β γ : C.ι, C.deg α + C.deg β ≠ C.deg γ → Dd C Δ α β γ = 0 := by
    intro α β γ h
    apply hdeg
    show -C.deg γ - (-C.deg α + -C.deg β) ≠ 0
    omega
  -- the bilinear map
  let mulΔ : (C.ι → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (cupDelta C Δ)
      (by
        intro a a' b; funext γ
        simp only [cupDelta_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; ring)
      (by
        intro c a b; funext γ
        simp only [cupDelta_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; ring)
      (by
        intro a b b'; funext γ
        simp only [cupDelta_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; ring)
      (by
        intro c a b; funext γ
        simp only [cupDelta_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; ring)
  have hmul : ∀ a b, mulΔ a b = cupDelta C Δ a b := fun a b => rfl
  let P : CupProduct C :=
    { mul := mulΔ
      deg_mul := by
        intro p q a b ha hb
        rw [hmul]
        intro x hx
        rw [cupDelta_apply]
        apply Finset.sum_eq_zero
        intro α _
        apply Finset.sum_eq_zero
        intro β _
        by_cases h1 : C.deg α = p
        · by_cases h2 : C.deg β = q
          · rw [hdeg' α β x (by omega), zero_mul]
          · rw [hb β h2]; ring
        · rw [ha α h1]; ring
      leibniz := by
        intro a b
        simp only [hmul]
        funext γ
        rw [Pi.add_apply, cobd_apply, cupDelta_apply, cupDelta_apply]
        simp only [cupDelta_apply, cobd_apply]
        rw [S1, S2, S3, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro α _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro β _
        rw [← mul_add]
        congr 1
        have h := cyc C Δ hker' α β γ
        have h' := eq_neg_of_add_eq_zero_left h
        rw [h', ZMod.neg_eq_self_mod_two] }
  refine ⟨P, fun a b => rfl, ?_, ?_⟩
  · intro p q w h1 h2
    refine ⟨?_, ?_⟩
    · intro xp xq hp hq
      show (Finset.univ.filter fun x =>
        cupDelta C Δ (C.basisVec xp) (C.basisVec xq) x ≠ 0).card ≤ w
      simp only [mul_basis]
      exact h2 xp xq hp hq
    · intro x hx
      show (Finset.univ.filter fun pr : C.ι × C.ι => C.deg pr.1 = p ∧ C.deg pr.2 = q ∧
        cupDelta C Δ (C.basisVec pr.1) (C.basisVec pr.2) x ≠ 0).card ≤ w
      simp only [mul_basis]
      exact h1 x hx
  · intro p q w h1 h2
    refine ⟨?_, ?_⟩
    · intro xp hp
      show (Finset.univ.filter fun xq => C.deg xq = q ∧
          cupDelta C Δ (C.basisVec xp) (C.basisVec xq) ≠ 0).card ≤ w
      have e : (Finset.univ.filter fun xq => C.deg xq = q ∧
          cupDelta C Δ (C.basisVec xp) (C.basisVec xq) ≠ 0) =
          (Finset.univ.filter fun β : C.ι => C.deg β = q ∧ ∃ γ : C.ι, Dd C Δ xp β γ ≠ 0) := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq, hne⟩
          refine ⟨hq, ?_⟩
          by_contra hcon
          push Not at hcon
          apply hne
          funext γ
          rw [mul_basis]
          exact hcon γ
        · rintro ⟨hq, γ, hγ⟩
          refine ⟨hq, fun h => hγ ?_⟩
          rw [← mul_basis, h]
          rfl
      rw [e]
      exact h1 xp hp
    · intro xq hq
      show (Finset.univ.filter fun xp => C.deg xp = p ∧
          cupDelta C Δ (C.basisVec xp) (C.basisVec xq) ≠ 0).card ≤ w
      have e : (Finset.univ.filter fun xp => C.deg xp = p ∧
          cupDelta C Δ (C.basisVec xp) (C.basisVec xq) ≠ 0) =
          (Finset.univ.filter fun α : C.ι => C.deg α = p ∧ ∃ γ : C.ι, Dd C Δ α xq γ ≠ 0) := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq, hne⟩
          refine ⟨hq, ?_⟩
          by_contra hcon
          push Not at hcon
          apply hne
          funext γ
          rw [mul_basis]
          exact hcon γ
        · rintro ⟨hq, γ, hγ⟩
          refine ⟨hq, fun h => hγ ?_⟩
          rw [← mul_basis, h]
          rfl
      rw [e]
      exact h2 xq hq
