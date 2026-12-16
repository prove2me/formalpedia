-- Prove2me | Theorems.hex_13.hex_64.Thm_GlobalTheory_T_exists_coproductThickening_quotient_freeThickening
-- name    : GlobalTheory.T.exists_coproductThickening_quotient_freeThickening
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:04:44.19348+00:00
-- url     : https://prove2.me/theorems/1364281a-c426-5bf9-b50d-b7435e762d4f
-- title:
--   T: exists coproduct Thickening quotient free Thickening
-- statement:
--   The T construction uses the exists coproduct Thickening quotient free Thickening property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoproductThickeningQuotientFreeThickeningStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoproductThickeningQuotientFreeThickeningStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningQuotientFreeThickening
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningQuotientFreeThickeningStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.T.exists_coproductThickening_quotient_freeThickening : ∀ (D : Data) (Λ : Lift D) (n : ℕ) (U : AffOp D.X) (T : Thick D.κ D.t), IsLev T.δ (n + 1) → ⊤ ≤ (T.x ≫ D.i) ⁻¹ᵁ U.unop.1 → ∃ (F G : Thick D.κ D.t) (u : T ⟶ F) (q : F ⟶ G) (r : Λ.L.obj U ⟶ G), (KK D.κ D.t).QAt u ∧ IsLev F.δ (n + 1) ∧ Function.Surjective q.φ ∧ (∀ b, q.φ b ∈ G.J → b ∈ F.J) ∧ IsCop (n + 1) (u ≫ q) r := by sorry
