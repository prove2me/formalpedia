-- Prove2me | Theorems.hex_22.hex_1c.Thm_UpperTheory_cech_nerve_restrict_open
-- name    : UpperTheory.cech_nerve_restrict_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:57.279137+00:00
-- url     : https://prove2.me/theorems/221c3af2-d675-5dfb-9109-a3ebdbb85267
-- title:
--   Upper Theory: cech nerve restrict open
-- statement:
--   The Upper Theory construction uses the cech nerve restrict open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNerveRestrictOpen.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNerveRestrictOpen.lean#L42-L67

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_22.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRestrictOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut

theorem UpperTheory.cech_nerve_restrict_open :
    ∀ {V Y : Scheme.{0}} (f : V ⟶ Y) (W : Y.Opens), ∃ ψ : cech (f ∣_ W) ⟶ cech f, ψ ≫ cechAug f = cechAug (f ∣_ W) ≫ sch.map W.ι ∧
      ∀ (p : ℕ) (Z : Scheme.{0}) (g : Z ⟶ Y) (e : yoneda.obj Z ≅ (cech f).obj (op (SimplexCategory.mk p))), e.hom ≫ (cechAug f).app (op (SimplexCategory.mk p)) = yoneda.map g →
        ∃ e' : yoneda.obj (g ⁻¹ᵁ W : Scheme.{0}) ≅ (cech (f ∣_ W)).obj (op (SimplexCategory.mk p)), e'.hom ≫ ψ.app (op (SimplexCategory.mk p)) = yoneda.map (g ⁻¹ᵁ W).ι ≫ e.hom := by sorry
