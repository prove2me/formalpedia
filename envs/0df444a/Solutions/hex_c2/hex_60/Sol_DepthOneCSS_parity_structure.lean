-- Prove2me | solution 1 for DepthOneCSS.parity_structure
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:54.237354+00:00
-- url     : https://prove2.me/submissions/7fe2ceb5-8d60-4e8e-8870-b0e70bf13ca1

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_c2603747

/-- Product of a list of diagonal matrices is diagonal with the pointwise list product. -/
lemma prod_diagonal_list {N : Type*} [Fintype N] [DecidableEq N] {α : Type*}
    (l : List α) (g : α → N → ℂ) :
    (l.map (fun a => Matrix.diagonal (g a))).prod
      = Matrix.diagonal (fun x => (l.map (fun a => g a x)).prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

/-- `exp(∑ F)` as a toList product of per-term exponentials. -/
lemma exp_sum_eq_prod_toList {K : Type*} [Fintype K] (F : K → ℝ) :
    Complex.exp (((∑ k, F k : ℝ) : ℂ) * Complex.I)
      = (univ.toList.map fun k => Complex.exp (((F k : ℝ) : ℂ) * Complex.I)).prod := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Finset.prod_map_toList]

lemma zmod2_mul (a b : ZMod 2) : a * b = if a = 1 then b else 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma tphase (b : ZMod 2) : (if b = 0 then (1 : ℂ) else -1) = 1 - 2 * (b.val : ℂ) := by
  by_cases h : b = 0
  · subst h; rw [if_pos rfl]; norm_num [show (0 : ZMod 2).val = 0 from by decide]
  · rw [if_neg h]
    have hb : b = 1 := by
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with h0 | h1
      · exact absurd h0 h
      · exact h1
    subst hb
    norm_num [show (1 : ZMod 2).val = 1 from by decide]

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- `parities M x i` equals the parity of `F_i` on `x`. -/
lemma parities_eq_parity (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) (i : σ) :
    parities M x i = parity (setF M i) x := by
  have hnotmem : Sum.inl i ∉
      (univ.filter (fun q => M i q = 1)).map Function.Embedding.inr := by
    simp
  rw [parity, setF, Finset.sum_insert hnotmem, Finset.sum_map]
  simp only [parities, seedPart, kernelPart, Pi.add_apply, Matrix.mulVec_apply_eq_sum,
    Function.Embedding.inr_apply]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  rw [zmod2_mul]

/-- The extend-by-zero lift of a restricted vector. -/
def extend (A : Finset (σ ⊕ κ)) (p : {i // i ∈ A} → ZMod 2) : BVec (σ ⊕ κ) :=
  fun z => if h : z ∈ A then p ⟨z, h⟩ else 0

lemma extend_mem (A : Finset (σ ⊕ κ)) (p : {i // i ∈ A} → ZMod 2) (z : σ ⊕ κ) (hz : z ∈ A) :
    extend A p z = p ⟨z, hz⟩ := by simp [extend, hz]

/-- A diagonal phase gate whose phase depends only on bits in `A` is supported on `A`. -/
lemma diagPhase_supportedOn (A : Finset (σ ⊕ κ)) (φ : BVec (σ ⊕ κ) → ℝ)
    (hφ : ∀ x y : BVec (σ ⊕ κ), (∀ z ∈ A, x z = y z) → φ x = φ y) :
    SupportedOn A (diagPhase φ) := by
  refine ⟨fun p p' => if p = p' then Complex.exp (((φ (extend A p) : ℝ) : ℂ) * Complex.I) else 0,
    ?_⟩
  intro x y
  simp only [diagPhase, Matrix.diagonal_apply]
  by_cases hout : ∀ i, i ∉ A → x i = y i
  · rw [if_pos hout]
    by_cases hin : (fun i : {i // i ∈ A} => x i.1) = (fun i => y i.1)
    · have hxy : x = y := by
        funext z
        by_cases hz : z ∈ A
        · exact congrFun hin ⟨z, hz⟩
        · exact hout z hz
      rw [if_pos hxy, if_pos hin]
      have hval : φ (extend A (fun i : {i // i ∈ A} => x i.1)) = φ x := by
        apply hφ
        intro z hz
        rw [extend_mem A _ z hz]
      rw [hval]
    · have hxy : x ≠ y := fun h => hin (by rw [h])
      rw [if_neg hxy, if_neg hin]
  · rw [if_neg hout]
    have hxy : x ≠ y := fun h => hout (fun i _ => by rw [h])
    rw [if_neg hxy]

/-- Membership in `setF`. -/
lemma mem_setF (M : Matrix σ κ (ZMod 2)) (i : σ) (z : σ ⊕ κ) :
    z ∈ setF M i ↔ z = Sum.inl i ∨ ∃ q, M i q = 1 ∧ z = Sum.inr q := by
  simp only [setF, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.inr_apply]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

end P2M_c2603747

open P2M_c2603747

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) :
    (∃ c : ℂ, ‖c‖ = 1 ∧
      parityLayer M (fun s => ∑ i, Real.pi / 4 * ((s i).val : ℝ)) =
        c • ((univ.toList.map fun i => tParity (setF M i)).prod)) ∧
    (∀ θ : σ → ZMod 2 → ℝ, SetsDisjoint M →
      parityLayer M (fun s => ∑ i, θ i (s i)) =
          (univ.toList.map fun i => diagPhase fun x => θ i (parity (setF M i) x)).prod ∧
        (∀ i, SupportedOn (setF M i) (diagPhase fun x => θ i (parity (setF M i) x))) ∧
        ∀ i j, i ≠ j → Disjoint (setF M i) (setF M j)) ∧
    (∀ (J : Type) [Fintype J] [DecidableEq J] (G : J → Finset σ)
      (φ : (j : J) → ({i // i ∈ G j} → ZMod 2) → ℝ),
      (∀ j j', j ≠ j' → Disjoint (G j) (G j')) →
      parityLayer M (fun s => ∑ j, φ j (fun i => s i.1)) =
          (univ.toList.map fun j => parityLayer M (fun s => φ j (fun i => s i.1))).prod ∧
        (∀ j, SupportedOn ((G j).biUnion (setF M)) (parityLayer M (fun s => φ j (fun i => s i.1)))) ∧
        ((∀ j j' i i', i ∈ G j → i' ∈ G j' → (setF M i ∩ setF M i').Nonempty → j = j') →
          ∀ j j', j ≠ j' → Disjoint ((G j).biUnion (setF M)) ((G j').biUnion (setF M)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a)
    refine ⟨Complex.exp (∑ _i : σ, (((Real.pi / 8 : ℝ) : ℂ)) * Complex.I), ?_, ?_⟩
    · rw [show (∑ _i : σ, (((Real.pi / 8 : ℝ) : ℂ)) * Complex.I)
            = (((∑ _i : σ, Real.pi / 8 : ℝ)) : ℂ) * Complex.I from by
              rw [← Finset.sum_mul, ← Complex.ofReal_sum]]
      exact Complex.norm_exp_ofReal_mul_I _
    · simp only [tParity]
      rw [prod_diagonal_list univ.toList
        (fun i x => Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ)) * Complex.I *
          (if parity (setF M i) x = 0 then 1 else -1)))]
      ext x y
      rw [Matrix.smul_apply]
      simp only [parityLayer, diagPhase, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true]
        rw [Finset.prod_map_toList, ← Complex.exp_sum, ← Complex.exp_add]
        congr 1
        simp only [parities_eq_parity]
        rw [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [tphase]
        push_cast
        ring
      · simp only [if_neg hxy, mul_zero]
  · -- Part (b)
    intro θ hdisj
    refine ⟨?_, ?_, ?_⟩
    · -- (b.1)
      simp only [diagPhase]
      rw [prod_diagonal_list univ.toList
        (fun i x => Complex.exp (((θ i (parity (setF M i) x) : ℝ) : ℂ) * Complex.I))]
      simp only [parityLayer, diagPhase]
      congr 1
      funext x
      rw [← exp_sum_eq_prod_toList (fun i => θ i (parity (setF M i) x))]
      simp only [parities_eq_parity]
    · -- (b.2)
      intro i
      apply diagPhase_supportedOn
      intro x y h
      congr 1
      simp only [parity]
      exact Finset.sum_congr rfl (fun z hz => h z hz)
    · -- (b.3)
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      rw [mem_setF] at hzi hzj
      rcases hzi with hi | ⟨q, hq, rfl⟩
      · rcases hzj with hj | ⟨q', hq', hqeq⟩
        · exact hij (Sum.inl_injective (hi ▸ hj))
        · exact Sum.inl_ne_inr (hi ▸ hqeq)
      · rcases hzj with hj | ⟨q', hq', hqeq⟩
        · exact Sum.inr_ne_inl hj
        · have : q = q' := Sum.inr_injective hqeq
          subst this
          exact hij (hdisj q i j hq hq')
  · -- Part (c)
    intro J _ _ G φ _
    refine ⟨?_, ?_, ?_⟩
    · -- (c.1)
      simp only [parityLayer, diagPhase]
      rw [prod_diagonal_list univ.toList
        (fun j x => Complex.exp (((φ j (fun i => (parities M x) i.1) : ℝ) : ℂ) * Complex.I))]
      congr 1
      funext x
      rw [← exp_sum_eq_prod_toList (fun j => φ j (fun i => (parities M x) i.1))]
    · -- (c.2)
      intro j
      simp only [parityLayer]
      apply diagPhase_supportedOn
      intro x y h
      congr 1
      funext ii
      obtain ⟨i, hi⟩ := ii
      show parities M x i = parities M y i
      rw [parities_eq_parity, parities_eq_parity]
      simp only [parity]
      apply Finset.sum_congr rfl
      intro z hz
      exact h z (Finset.mem_biUnion.mpr ⟨i, hi, hz⟩)
    · -- (c.3)
      intro H j j' hjj'
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [Finset.mem_biUnion] at hz hz'
      obtain ⟨i, hi, hzi⟩ := hz
      obtain ⟨i', hi', hzi'⟩ := hz'
      exact hjj' (H j j' i i' hi hi' ⟨z, Finset.mem_inter.mpr ⟨hzi, hzi'⟩⟩)
