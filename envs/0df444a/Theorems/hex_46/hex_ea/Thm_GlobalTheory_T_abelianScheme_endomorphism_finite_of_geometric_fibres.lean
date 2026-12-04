-- Prove2me | Theorems.hex_46.hex_ea.Thm_GlobalTheory_T_abelianScheme_endomorphism_finite_of_geometric_fibres
-- name    : GlobalTheory.T.abelianScheme_endomorphism_finite_of_geometric_fibres
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:21.498495+00:00
-- url     : https://prove2.me/theorems/46eaa243-5233-5203-9ba6-ae8f6cbe7ed4
-- title:
--   T: abelian Scheme endomorphism finite of geometric fibres
-- statement:
--   The T construction uses the abelian Scheme endomorphism finite of geometric fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeEndomorphismFiniteOfGeometricFibresStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeEndomorphismFiniteOfGeometricFibresStatement.lean#L10-L13

import Mathlib
import Definitions.hex_0c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismFiniteOfGeometricFibres
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_7c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismFiniteOfGeometricFibresStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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

theorem GlobalTheory.T.abelianScheme_endomorphism_finite_of_geometric_fibres : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A], IsAbelianScheme A → ∀ (φ : A ⟶ A),
    (∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S), IsFinite ((Over.pullback t).map φ).left) →
    IsFinite φ.left := by sorry
