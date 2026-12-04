-- Prove2me | Theorems.hex_3d.hex_a8.Thm_GlobalTheory_T_flat_of_finite_flat_geometric_fibres_over_base
-- name    : GlobalTheory.T.flat_of_finite_flat_geometric_fibres_over_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:43:00.459623+00:00
-- url     : https://prove2.me/theorems/3da8364c-a2d3-5336-a8a2-4ae7100e7a56
-- title:
--   T: flat of finite flat geometric fibres over base
-- statement:
--   The T construction uses the flat of finite flat geometric fibres over base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfFiniteFlatGeometricFibresOverBaseStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfFiniteFlatGeometricFibresOverBaseStatement.lean#L10-L14

import Mathlib
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfFiniteFlatGeometricFibresOverBase
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_e7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfFiniteFlatGeometricFibresOverBaseStatement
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

theorem GlobalTheory.T.flat_of_finite_flat_geometric_fibres_over_base : ∀ (S : Scheme.{0}) (X Y : Over S) (f : X ⟶ Y), Flat X.hom → LocallyOfFinitePresentation X.hom →
    LocallyOfFinitePresentation Y.hom → IsFinite f.left →
    (∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S), Flat ((Over.pullback t).map f).left) →
    Flat f.left := by sorry
