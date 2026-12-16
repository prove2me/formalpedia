-- Prove2me | Theorems.hex_1d.hex_b5.Thm_GlobalTheory_T_exists_quotient_abelianVariety_by_finiteSubgroup
-- name    : GlobalTheory.T.exists_quotient_abelianVariety_by_finiteSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:34:09.646832+00:00
-- url     : https://prove2.me/theorems/1db5c674-9553-5cc6-9635-2d949e0bd8a6
-- title:
--   T: exists quotient abelian Variety by finite Subgroup
-- statement:
--   The T construction uses the exists quotient abelian Variety by finite Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientAbelianVarietyByFiniteSubgroupStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientAbelianVarietyByFiniteSubgroupStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianVarietyByFiniteSubgroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianVarietyByFiniteSubgroupStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_quotient_abelianVariety_by_finiteSubgroup : ∀ (K : Type) [Field K] (A : AbVar K) (H : Over (Sp K)) [GrpObj H] (i : H ⟶ A.X), IsMonHom i → Mono i → IsFinite H.hom → ∃ (B : AbVar K) (q : A ⟶ B), IsIsogeny q ∧ ∀ (T : Over (Sp K)) (x : T ⟶ A.X), x ≫ q.hom = 1 ↔ ∃ y, y ≫ i = x := by sorry
