-- Prove2me | Theorems.hex_0c.hex_5c.Thm_GlobalTheory_T_finrank_finiteFlat_torsion_subscheme_eq_card_points
-- name    : GlobalTheory.T.finrank_finiteFlat_torsion_subscheme_eq_card_points
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:13.003488+00:00
-- url     : https://prove2.me/theorems/0c5cf383-515d-59b2-833d-abd1f1a67da4
-- title:
--   T: finrank finite Flat torsion subscheme eq card points
-- statement:
--   The T construction uses the finrank finite Flat torsion subscheme eq card points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiniteFlatTorsionSubschemeEqCardPointsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiniteFlatTorsionSubschemeEqCardPointsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiniteFlatTorsionSubschemeEqCardPointsStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_finiteFlat_torsion_subscheme_eq_card_points : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ (K : Over S) (i : K ⟶ A) (c : ℕ), Mono i → IsFinite K.hom → Flat K.hom → i ^ c = 1 → ∀ (k : Type) [Field k] [IsAlgClosed k], (c : k) ≠ 0 → ∀ (y : Sp k ⟶ S) (z : Sp k), K.hom.finrank (y z) = Nat.card (Over.mk y ⟶ K) := by sorry
