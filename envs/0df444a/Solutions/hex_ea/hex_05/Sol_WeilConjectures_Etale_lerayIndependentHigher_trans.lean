-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentHigher_trans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:32.205641+00:00
-- url     : https://prove2.me/submissions/a895ae8a-794d-48fd-b632-540cd3d32842

import Mathlib
import Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
import Theorems.hex_41.hex_a3.Thm_WeilConjectures_Etale_lerayIndependentNatIso_trans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentHigher_trans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Cocycle condition for the change-of-model isomorphisms -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P₁ P₂ P₃ S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j₁ : X ⟶ P₁) [IsOpenImmersion j₁] (p₁ : P₁ ⟶ S) [IsProper p₁]
    (j₂ : X ⟶ P₂) [IsOpenImmersion j₂] (p₂ : P₂ ⟶ S) [IsProper p₂]
    (j₃ : X ⟶ P₃) [IsOpenImmersion j₃] (p₃ : P₃ ⟶ S) [IsProper p₃]
    [LocallyOfFiniteType (p₁ ≫ w)] [LocallyOfFiniteType (p₂ ≫ w)] [LocallyOfFiniteType (p₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp₁ : LocallyProjective K p₁) (hp₂ : LocallyProjective K p₂) (hp₃ : LocallyProjective K p₃)
    (h₁₂ : j₁ ≫ p₁ = j₂ ≫ p₂) (h₂₃ : j₂ ≫ p₂ = j₃ ≫ p₃) {D : Type} [Category D]
    (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ) :
    lerayIndependentHigher w j₁ p₁ j₂ p₂ hp₁ hp₂ h₁₂ G hG n ≪≫
        lerayIndependentHigher w j₂ p₂ j₃ p₃ hp₂ hp₃ h₂₃ G hG n =
      lerayIndependentHigher w j₁ p₁ j₃ p₃ hp₁ hp₃ (h₁₂.trans h₂₃) G hG n := by
  have e : lerayIndependentO w j₁ p₁ j₂ p₂ hp₁ hp₂ h₁₂ _ hG ≪≫ lerayIndependentO w j₂ p₂ j₃ p₃ hp₂ hp₃ h₂₃ _ hG =
      lerayIndependentO w j₁ p₁ j₃ p₃ hp₁ hp₃ (h₁₂.trans h₂₃) _ hG := by
    rw [lerayIndependentO_def, lerayIndependentO_def, lerayIndependentO_def]
    exact lerayIndependentNatIso_trans w j₁ p₁ j₂ p₂ j₃ p₃ hp₁ hp₂ hp₃ h₁₂ h₂₃ _ hG
  unfold lerayIndependentHigher
  rw [← e]
  ext x
  simp

end WeilConjectures.Etale
end

end
