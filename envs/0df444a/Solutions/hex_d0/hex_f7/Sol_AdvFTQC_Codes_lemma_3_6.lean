-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:20:43.856457+00:00
-- url     : https://prove2.me/submissions/af88b3f2-8be8-4c9e-8589-b385a34d010a

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation


open Polynomial

theorem adv36_polySpace {F : Type*} [Field F] (k : ℕ) :
    AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) (k : ℝ)) = Polynomial.degreeLT F k := by
  classical
  rw [AdvFTQC.Codes.polySpace1, Polynomial.degreeLT_eq_span_X_pow]
  congr 1
  ext p
  simp [Set.mem_Ico]

theorem adv36_finrank_map {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (S : Submodule F V)
    (hf : ∀ x ∈ S, f x = 0 → x = 0) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  have hinj : Function.Injective (f.comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hf x x.2 hx)
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

theorem adv36_finrank_dual {F N : Type*} [Field F] [Fintype N] (C : Submodule F (N → F)) :
    Module.finrank F (AdvFTQC.Codes.dual C) = Fintype.card N - Module.finrank F C := by
  classical
  have hB : (Matrix.toBilin' (1 : Matrix N N F)).Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).2 (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have h : AdvFTQC.Codes.dual C = (Matrix.toBilin' (1 : Matrix N N F)).orthogonal C := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff,
      Matrix.toBilin'_apply', Matrix.one_mulVec]
    constructor
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
  rw [h, LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card]

theorem adv36_finrank_ev {F : Type*} [Field F] (E : Finset F) (k : ℕ) (hk : k ≤ E.card) :
    Module.finrank F ((Polynomial.degreeLT F k).map (AdvFTQC.Codes.evalOn1 F E)) = k := by
  rw [adv36_finrank_map, (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  intro p hp h0
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E ?_ ?_
  · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hp) (by exact_mod_cast hk)
  · intro x hx
    exact congrFun h0 ⟨x, hx⟩

theorem adv36_finrank_weight {F P : Type*} [Field F] (β : P → F) (hβ : ∀ x, β x ≠ 0)
    (C : Submodule F (P → F)) :
    Module.finrank F (AdvFTQC.Codes.weightCode β C) = Module.finrank F C := by
  rw [AdvFTQC.Codes.weightCode, adv36_finrank_map]
  intro x _ h
  funext p
  have := congrFun h p
  simp only [AdvFTQC.Codes.hadamardMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    mul_eq_zero] at this
  exact this.resolve_left (hβ p)

theorem adv36_mul_mem {F : Type*} [Field F] {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : 1 ≤ n) {f g : F[X]}
    (hf : f ∈ Polynomial.degreeLT F ℓ) (hg : g ∈ Polynomial.degreeLT F (n - ℓ)) :
    g * f ∈ Polynomial.degreeLT F (n - 1) := by
  by_cases f0 : f = 0
  · simp [f0]
  by_cases g0 : g = 0
  · simp [g0]
  rw [Polynomial.mem_degreeLT] at hf hg ⊢
  rw [← Polynomial.natDegree_lt_iff_degree_lt f0] at hf
  rw [← Polynomial.natDegree_lt_iff_degree_lt g0] at hg
  rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero g0 f0), Polynomial.natDegree_mul g0 f0]
  omega

theorem adv36_w {F : Type*} [Field F] (E : Finset F) (hn : 1 ≤ E.card) :
    ∃ w : E → F, (∀ x, w x ≠ 0) ∧
      ∀ p ∈ Polynomial.degreeLT F (E.card - 1), w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 := by
  classical
  set C := (Polynomial.degreeLT F (E.card - 1)).map (AdvFTQC.Codes.evalOn1 F E) with hC
  have hdim : Module.finrank F (AdvFTQC.Codes.dual C) = 1 := by
    rw [adv36_finrank_dual, hC, adv36_finrank_ev E _ (Nat.sub_le _ _), Fintype.card_coe]
    omega
  have hne : AdvFTQC.Codes.dual C ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have horth : ∀ p ∈ Polynomial.degreeLT F (E.card - 1),
      w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 :=
    fun p hp => hw _ (Submodule.mem_map_of_mem hp)
  refine ⟨w, ?_, horth⟩
  intro x0 hx0
  apply hw0
  funext x1
  by_cases h10 : x1 = x0
  · rw [h10, hx0]; rfl
  set s : Finset F := ((E.erase x0.1).erase x1.1) with hs
  have hsc : s.card = E.card - 2 := by
    rw [hs, Finset.card_erase_of_mem, Finset.card_erase_of_mem x0.2]
    · omega
    · exact Finset.mem_erase.2 ⟨fun h => h10 (Subtype.ext h), x1.2⟩
  have hmem : Lagrange.nodal s id ∈ Polynomial.degreeLT F (E.card - 1) := by
    rw [Polynomial.mem_degreeLT, Lagrange.degree_nodal, hsc]
    have : 2 ≤ E.card := by
      have h2 : ({x0.1, x1.1} : Finset F) ⊆ E := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact x0.2
        · rw [Finset.mem_singleton.1 hy]; exact x1.2
      have := Finset.card_le_card h2
      rwa [Finset.card_pair (fun h => h10 (Subtype.ext h.symm))] at this
    exact_mod_cast (by omega : E.card - 2 < E.card - 1)
  have h := horth _ hmem
  rw [dotProduct, Finset.sum_eq_single x1] at h
  · have hev : (AdvFTQC.Codes.evalOn1 F E (Lagrange.nodal s id)) x1 ≠ 0 := by
      show (Lagrange.nodal s id).eval x1.1 ≠ 0
      rw [Lagrange.eval_nodal]
      refine Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 ?_
      intro h'
      rw [hs] at hy
      simp only [id] at h'
      rw [← h'] at hy
      simp at hy
    exact (mul_eq_zero.1 h).resolve_right hev
  · intro b _ hb
    by_cases hb0 : b = x0
    · rw [hb0, hx0, zero_mul]
    · have : b.1 ∈ s := by
        rw [hs]
        exact Finset.mem_erase.2 ⟨fun h => hb (Subtype.ext h),
          Finset.mem_erase.2 ⟨fun h => hb0 (Subtype.ext h), b.2⟩⟩
      show w b * (Lagrange.nodal s id).eval b.1 = 0
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero this (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem adv36_main {F : Type*} [Field F] [Fintype F] (E : Finset F) (ℓ : ℕ) (hℓ : ℓ ≤ E.card)
    (β : E → F) (hβ : ∀ x, β x ≠ 0) :
    ∃ β' : E → F, (∀ x, β' x ≠ 0) ∧
      AdvFTQC.Codes.dual (AdvFTQC.Codes.weightCode β
        ((AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) ℓ)).map (AdvFTQC.Codes.evalOn1 F E))) =
        AdvFTQC.Codes.weightCode β'
          ((AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) ((E.card : ℝ) - ℓ))).map
            (AdvFTQC.Codes.evalOn1 F E)) := by
  classical
  have hk : ((E.card : ℝ) - ℓ) = ((E.card - ℓ : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ]
  rw [hk, adv36_polySpace, adv36_polySpace]
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have : IsEmpty E := by
      rw [Finset.card_eq_zero] at h0
      subst h0
      infer_instance
    exact ⟨fun _ => 1, fun _ => one_ne_zero, Subsingleton.elim _ _⟩
  obtain ⟨w, hw, horth⟩ := adv36_w E hpos
  have hβ' : ∀ x, w x / β x ≠ 0 := fun x => div_ne_zero (hw x) (hβ x)
  refine ⟨fun x => w x / β x, hβ', ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have h := horth _ (adv36_mul_mem hℓ hpos hf hg)
    rw [← h]
    simp only [dotProduct, AdvFTQC.Codes.hadamardMul, AdvFTQC.Codes.evalOn1, LinearMap.coe_mk,
      AddHom.coe_mk, Polynomial.eval_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp [hβ x]
  · rw [adv36_finrank_weight _ hβ', adv36_finrank_ev _ _ (Nat.sub_le _ _), adv36_finrank_dual,
      adv36_finrank_weight _ hβ, adv36_finrank_ev _ _ hℓ, Fintype.card_coe]

open AdvFTQC.Codes in
theorem solution {F : Type*} [Field F] [Fintype F] (E : Finset F) (ℓ : ℕ) (hℓ : ℓ ≤ E.card)
    (β : E → F) (hβ : ∀ x, β x ≠ 0) :
    ∃ β' : E → F, (∀ x, β' x ≠ 0) ∧
      dual (weightCode β ((polySpace1 F (Set.Ico (0 : ℝ) ℓ)).map (evalOn1 F E))) =
        weightCode β'
          ((polySpace1 F (Set.Ico (0 : ℝ) ((E.card : ℝ) - ℓ))).map (evalOn1 F E)) :=
  adv36_main E ℓ hℓ β hβ
