-- Prove2me | Theorems.hex_3a.hex_86.Thm_P2M_GlobalTheory_Serre_Summand_toLin__matrix_b90a43fefd0f
-- name    : P2M_GlobalTheory_Serre_Summand_toLin__matrix_b90a43fefd0f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:25.845834+00:00
-- url     : https://prove2.me/theorems/3a86e31b-c5a2-4882-9a0e-b839de912ebe
-- title:
--   P2 M Global Theory Serre Summand to Lin  matrix b90a43fefd0f: P2 M Global Theory Serre Summand to Lin  matrix b90a43fefd0f
-- statement:
--   The P2 M Global Theory Serre Summand to Lin  matrix b90a43fefd0f construction uses the P2 M Global Theory Serre Summand to Lin  matrix b90a43fefd0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1176-L1176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1176-L1176

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
variable {G : Over S} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.Serre.Summand
variable (P : Summand O M) (a : OAct O G)

theorem P2M_GlobalTheory_Serre_Summand_toLin__matrix_b90a43fefd0f : Matrix.toLin' P.matrix = P.incl ∘ₗ P.proj := by sorry

alias «GlobalTheory».«Serre».«Summand».«toLin'_matrix» := P2M_GlobalTheory_Serre_Summand_toLin__matrix_b90a43fefd0f
