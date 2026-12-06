-- Prove2me | solution 1 for CombOpt.MatroidIntersectionPolytope.theorem_8_19
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:23:54.731377+00:00
-- url     : https://prove2.me/submissions/5abf659c-a90d-41ae-a556-df88b46b80de

import Mathlib
import Definitions.hex_33.hex_34.Def_CombOpt_MatroidIntersectionPolytope_FinMatroid
import Definitions.hex_f5.hex_0f.Def_CombOpt_MatroidIntersectionPolytope_rank
import Definitions.hex_46.hex_61.Def_CombOpt_TJoin_charVec
import Definitions.hex_18.hex_20.Def_CombOpt_MatroidIntersectionPolytope_intersectionLP
import Theorems.hex_f9.hex_e9.Thm_CombOpt_MatroidIntersectionPolytope_theorem_8_20
open CombOpt.MatroidIntersectionPolytope Set
open scoped Matrix

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (M₁ M₂ : FinMatroid S)
    (c : S → ℝ) :
    ∃ J : Finset S, M₁.Indep J ∧ M₂.Indep J ∧ CombOpt.TJoin.charVec J ∈ intersectionLP M₁ M₂ ∧
      ∀ x ∈ intersectionLP M₁ M₂, ∑ e, c e * x e ≤ ∑ e, c e * CombOpt.TJoin.charVec J e := by
  classical
  let C := Finset.univ.filter fun J => M₁.Indep J ∧ M₂.Indep J
  have hC : C.Nonempty := ⟨∅,by simp [C,M₁.indep_empty,M₂.indep_empty]⟩
  obtain ⟨J,hJ,hmax⟩ := C.exists_max_image (fun K => c ⬝ᵥ CombOpt.TJoin.charVec K) hC
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hJ).2
  let X := {x : S → ℝ | ∃ L : Finset S, M₁.Indep L ∧ M₂.Indep L ∧ x = CombOpt.TJoin.charVec L}
  have eq : convexHull ℝ X = intersectionLP M₁ M₂ := theorem_8_20 M₁ M₂
  refine ⟨J,h1,h2,eq ▸ subset_convexHull ℝ X ⟨J,h1,h2,rfl⟩,?_⟩
  have hbound : convexHull ℝ X ⊆ {x | c ⬝ᵥ x ≤ c ⬝ᵥ CombOpt.TJoin.charVec J} := by
    apply convexHull_min
    · rintro x ⟨K,hk,hk',rfl⟩; exact hmax K (by simp [C,hk,hk'])
    · intro x hx y hy a b ha hb hab
      change c ⬝ᵥ (a • x + b • y) ≤ _
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  exact fun x hx => hbound (eq.symm ▸ hx)
