-- Prove2me | Theorems.hex_02.hex_ec.Thm_GlobalTheory_T_frobenius_twist_smooth_curve
-- name    : GlobalTheory.T.frobenius_twist_smooth_curve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:52:07.175588+00:00
-- url     : https://prove2.me/theorems/02eca6ef-d9dd-58c9-b5f8-43a8627005e5
-- title:
--   T: frobenius twist smooth curve
-- statement:
--   The T construction uses the frobenius twist smooth curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistSmoothCurveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistSmoothCurveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_54.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurve
import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurveStatement
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_twist_smooth_curve : ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [PerfectField k] [CharP k q] (C : Scheme.{0}) [a : Algebra k Γ(C, ⊤)], IsSmoothProjCurve k C → ∃ a' : Algebra k Γ(C, ⊤), @IsSmoothProjCurve k _ C a' ∧ frob C q (natCast_eq_zero C q k) ≫ @strHom k _ C a = @strHom k _ C a' := by sorry
