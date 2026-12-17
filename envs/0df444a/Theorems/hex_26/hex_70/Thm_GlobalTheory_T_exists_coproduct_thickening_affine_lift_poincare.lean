-- Prove2me | Theorems.hex_26.hex_70.Thm_GlobalTheory_T_exists_coproduct_thickening_affine_lift_poincare
-- name    : GlobalTheory.T.exists_coproduct_thickening_affine_lift_poincare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:05:18.434226+00:00
-- url     : https://prove2.me/theorems/26707457-818b-5e8c-8b26-d8f2c97469de
-- title:
--   T: exists coproduct thickening affine lift poincare
-- statement:
--   The T construction uses the exists coproduct thickening affine lift poincare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoproductThickeningAffineLiftPoincareStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoproductThickeningAffineLiftPoincareStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningAffineLiftPoincare
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningAffineLiftPoincareStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coproduct_thickening_affine_lift_poincare : ∀ (D : Data) (Λ : Lift D) (n : ℕ) (U : AffOp D.X) (T : Thick D.κ D.t), IsLev T.δ (n + 1) → ⊤ ≤ (T.x ≫ D.i) ⁻¹ᵁ U.unop.1 → ∃ (G : Thick D.κ D.t) (l : T ⟶ G) (r : Λ.L.obj U ⟶ G), IsCop (n + 1) l r ∧ (KK D.κ D.t).QAt l := by sorry
