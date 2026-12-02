-- Prove2me | solution 1 for SymCircMM.lemma_4_7_utility_count
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:16:19.852357+00:00
-- url     : https://prove2.me/submissions/377a7769-d57d-4d8b-846f-4c902f2d2035

import Mathlib
import Definitions.hex_83.hex_fd.Def_SymCircMM_util
import Theorems.hex_09.hex_3e.Thm_SymCircMM_lemma_4_4_restricted_outputs_independent
import Theorems.hex_a8.hex_fc.Thm_SymCircMM_lemma_4_6_orbit_sums

section
set_option autoImplicit false

namespace SymCircMM.Dev.Lem47

open SymCircMM

section
variable {ι F : Type} [Fintype ι] [Field F] {G : Subgroup (Equiv.Perm ι)}

theorem isotypic_inv (W : Subrepresentation (permRep F G)) (τ : G) {v : ι → F}
    (hv : v ∈ isotypic W) : permRep F G τ v ∈ isotypic W := by
  have : (isotypic W).map (permRep F G τ) ≤ isotypic W := by
    unfold isotypic
    rw [Submodule.map_iSup]
    refine iSup_le fun W' => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun h => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_iSup_of_mem W' (Submodule.mem_iSup_of_mem h
      (W'.apply_mem_toSubmodule τ hx))
  exact this ⟨v, hv, rfl⟩

theorem colPerm_mem [DecidableEq ι] (U : Submodule F (ι → F))
    (hU : ∀ (τ : G) v, v ∈ U → permRep F G τ v ∈ U) (σ : G) {X : Matrix ι ι F}
    (hX : X ∈ rowsIn U) : colPerm (σ : Equiv.Perm ι) X ∈ rowsIn U := by
  intro a
  exact hU σ⁻¹ _ (hX a)

theorem rowPerm_mem [DecidableEq ι] (U : Submodule F (ι → F))
    (hU : ∀ (τ : G) v, v ∈ U → permRep F G τ v ∈ U) (σ : G) {Y : Matrix ι ι F}
    (hY : Y ∈ colsIn U) : rowPerm (σ : Equiv.Perm ι) Y ∈ colsIn U := by
  intro b
  exact hU σ⁻¹ _ (hY b)

theorem mmForm_inv [DecidableEq ι] (a b : ι) (σ : Equiv.Perm ι) (X Y : Matrix ι ι F) :
    mmForm a b (colPerm σ X) (rowPerm σ Y) = mmForm a b X Y := by
  unfold mmForm
  exact Equiv.sum_comp σ (fun j => X a j * Y j b)

end

/-- Restriction of a bilinear function to a pair of subspaces. -/
def res {ι F : Type} [Field F] (A B : Submodule F (Matrix ι ι F)) :
    (Matrix ι ι F → Matrix ι ι F → F) →ₗ[F] (A × B → F) where
  toFun f p := f p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SymCircMM.Dev.Lem47

namespace SymCircMM

open scoped Classical in
open SymCircMM.Dev.Lem47 in
theorem chk_lemma_4_7_utility_count {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    {M : Type} [Fintype M] [MulAction G M] (L R : M → Module.Dual F (Matrix ι ι F))
    (hL : ∀ (σ : G) (m : M), L (σ • m) = (L m).comp (colPerm (σ : Equiv.Perm ι)))
    (hR : ∀ (σ : G) (m : M), R (σ • m) = (R m).comp (rowPerm (σ : Equiv.Perm ι)))
    (hout : ∀ a b, mmForm a b ∈ Submodule.span F (Set.range (gateForm L R)))
    {r : ℕ} (W W' : Fin r → Subrepresentation (permRep F G))
    (hW : ∀ s, (W s).toRepresentation.IsIrreducible)
    (hWW : ∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation))
    (hW' : ∀ s, Nonempty ((W' s).toRepresentation.Equiv (W s).toRepresentation.dual)) :
    Fintype.card ι ^ 2 * ∑ s, Module.finrank F (W s).toSubmodule ≤
      ∑ O : MulAction.orbitRel.Quotient G M, util W W' L R (Quotient.out O) := by
  -- orbit sums depend only on the orbit
  have hosum : ∀ m : M, orbitSum G L R m =
      orbitSum G L R (Quotient.out (Quotient.mk (MulAction.orbitRel G M) m)) := by
    intro m
    have h1 : m ∈ MulAction.orbit G (Quotient.out (Quotient.mk (MulAction.orbitRel G M) m)) :=
      by
        obtain ⟨y, hy⟩ := Quotient.mk_out (s := MulAction.orbitRel G M) m
        exact ⟨y⁻¹, by rw [← hy]; simp⟩
    have h2 := (MulAction.orbit_eq_iff.2 h1)
    simp only [orbitSum, h2]
  let T : Fin r → Finset (MulAction.orbitRel.Quotient G M) := fun s =>
    Finset.univ.filter (fun O => res (rowsIn (isotypic (W s))) (colsIn (isotypic (W' s)))
      (orbitSum G L R (Quotient.out O)) ≠ 0)
  have hT : ∀ s, Fintype.card ι ^ 2 ≤ (T s).card := by
    intro s
    set Ra := rowsIn (isotypic (W s))
    set Cb := colsIn (isotypic (W' s))
    have hli := lemma_4_4_restricted_outputs_independent G hG (W s) (W' s) (hW s) (hW' s)
    let v : ι × ι → (Ra × Cb → F) := fun ab => res Ra Cb (mmForm ab.1 ab.2)
    have hv : LinearIndependent F v := hli
    let wT : T s → (Ra × Cb → F) := fun O =>
      res Ra Cb (orbitSum G L R (Quotient.out O.1))
    have hmem : ∀ ab, v ab ∈ Submodule.span F (Set.range wT) := by
      intro ab
      have h46 := lemma_4_6_orbit_sums G hG L R hL hR (mmForm ab.1 ab.2)
        (fun σ _ X Y => mmForm_inv ab.1 ab.2 σ X Y) (hout _ _)
      have hle : Submodule.span F (Set.range (orbitSum G L R)) ≤
          (Submodule.span F (Set.range wT)).comap (res Ra Cb) := by
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        rw [hosum m]
        by_cases h : res Ra Cb (orbitSum G L R
            (Quotient.out (Quotient.mk (MulAction.orbitRel G M) m))) = 0
        · rw [h]; exact zero_mem _
        · exact Submodule.subset_span ⟨⟨Quotient.mk (MulAction.orbitRel G M) m, by simpa [T] using h⟩, rfl⟩
      exact hle h46
    have h1 := linearIndependent_le_span_aux' v hv (Set.range wT)
      (by rintro _ ⟨ab, rfl⟩; exact hmem ab)
    have h2 : Fintype.card (Set.range wT) ≤ Fintype.card (T s) := Fintype.card_range_le wT
    rw [Fintype.card_coe] at h2
    rw [Fintype.card_prod] at h1
    nlinarith
  -- nonvanishing implies utility contribution
  have hiso : ∀ s, (∀ (τ : G) v, v ∈ isotypic (W s) → permRep F G τ v ∈ isotypic (W s)) :=
    fun s τ v hv => isotypic_inv (W s) τ hv
  have hiso' : ∀ s, (∀ (τ : G) v, v ∈ isotypic (W' s) → permRep F G τ v ∈ isotypic (W' s)) :=
    fun s τ v hv => isotypic_inv (W' s) τ hv
  have hcond : ∀ s, ∀ O ∈ T s, ∃ X ∈ rowsIn (isotypic (W s)),
      ∃ Y ∈ colsIn (isotypic (W' s)), gateForm L R (Quotient.out O) X Y ≠ 0 := by
    intro s O hO
    have hO' := (Finset.mem_filter.1 hO).2
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hO'
    have hp' : orbitSum G L R (Quotient.out O) p.1 p.2 ≠ 0 := hp
    simp only [orbitSum, Finset.sum_apply] at hp'
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    obtain ⟨σ, rfl⟩ := (Finset.mem_filter.1 hm').2
    refine ⟨colPerm (σ : Equiv.Perm ι) p.1, colPerm_mem _ (hiso s) σ p.1.2,
      rowPerm (σ : Equiv.Perm ι) p.2, rowPerm_mem _ (hiso' s) σ p.2.2, ?_⟩
    simpa [gateForm, hL, hR] using hne
  have hutil : ∀ O : MulAction.orbitRel.Quotient G M,
      ∑ s, (if O ∈ T s then Module.finrank F (W s).toSubmodule else 0) ≤
        util W W' L R (Quotient.out O) := by
    intro O
    unfold util
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : O ∈ T s
    · rw [if_pos h, if_pos (hcond s O h)]
    · rw [if_neg h]; exact Nat.zero_le _
  calc Fintype.card ι ^ 2 * ∑ s, Module.finrank F (W s).toSubmodule
      = ∑ s, Fintype.card ι ^ 2 * Module.finrank F (W s).toSubmodule := Finset.mul_sum _ _ _
    _ ≤ ∑ s, (T s).card * Module.finrank F (W s).toSubmodule :=
        Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hT s)
    _ = ∑ s, ∑ O, (if O ∈ T s then Module.finrank F (W s).toSubmodule else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 2
        ext O; simp
    _ = ∑ O, ∑ s, (if O ∈ T s then Module.finrank F (W s).toSubmodule else 0) :=
        Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun O _ => hutil O

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_4_7_utility_count := @SymCircMM.chk_lemma_4_7_utility_count
