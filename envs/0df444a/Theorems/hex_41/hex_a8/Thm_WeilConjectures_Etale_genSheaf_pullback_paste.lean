-- Prove2me | Theorems.hex_41.hex_a8.Thm_WeilConjectures_Etale_genSheaf_pullback_paste
-- name    : WeilConjectures.Etale.genSheaf_pullback_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:35.872761+00:00
-- url     : https://prove2.me/theorems/41a88500-2e69-5b02-b213-505b3931100c
-- title:
--   Pullback identifications of generator sheaves compose
-- statement:
--   Let $w_1:X''\to X'$, $w_2:X'\to X$, $N\in\mathbb N$ and $A$ étale over $X$; write $(\mathbb Z/N)_A$ for the generator sheaf of $A$ and $\mathbb Z[A]\to(\mathbb Z/N)_A$ for its canonical section. Given maps $e_2:w_2^*(\mathbb Z/N)_A\to(\mathbb Z/N)_{A\times_XX'}$ and $e_1$ for $w_1$, both compatible with the canonical sections and the isomorphisms $w^*\mathbb Z[A]\cong\mathbb Z[A\times_XX']$, their composite (with $(w_2w_1)^*\cong w_1^*w_2^*$ and the map induced by $(A\times_XX')\times_{X'}X''\cong A\times_XX''$) is compatible in the same way for $w_2w_1$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.Etale.CohPb (bcComp)

theorem WeilConjectures.Etale.genSheaf_pullback_paste {X X' X'' : Scheme.{0}} (w₁ : X'' ⟶ X') (w₂ : X' ⟶ X)
    (N : ℕ) (A : X.Etale)
    (e₂ : (smallEtalePullback w₂).obj (genSheaf A N) ⟶ genSheaf ((smallEtaleBaseChange w₂).obj A) N)
    (he₂ : (smallEtalePullback w₂).map (freeToGen N A) ≫ e₂ =
      (pullbackFreeIso w₂ A).hom ≫ freeToGen N ((smallEtaleBaseChange w₂).obj A))
    (e₁ : (smallEtalePullback w₁).obj (genSheaf ((smallEtaleBaseChange w₂).obj A) N) ⟶
      genSheaf ((smallEtaleBaseChange w₁).obj ((smallEtaleBaseChange w₂).obj A)) N)
    (he₁ : (smallEtalePullback w₁).map (freeToGen N ((smallEtaleBaseChange w₂).obj A)) ≫ e₁ =
      (pullbackFreeIso w₁ ((smallEtaleBaseChange w₂).obj A)).hom ≫
        freeToGen N ((smallEtaleBaseChange w₁).obj ((smallEtaleBaseChange w₂).obj A))) :
    (smallEtalePullback (w₁ ≫ w₂)).map (freeToGen N A) ≫
        ((smallEtalePullbackComp w₁ w₂).hom.app (genSheaf A N) ≫ (smallEtalePullback w₁).map e₂ ≫ e₁ ≫
          genHomOf N ((bcComp w₁ w₂).inv.app A)) =
      (pullbackFreeIso (w₁ ≫ w₂) A).hom ≫ freeToGen N ((smallEtaleBaseChange (w₁ ≫ w₂)).obj A) := by sorry
