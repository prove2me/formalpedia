-- Prove2me | Theorems.hex_23.hex_7a.Thm_GlobalTheory_Grid_rk_eq
-- name    : GlobalTheory.Grid.rk_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:35.367156+00:00
-- url     : https://prove2.me/theorems/237a139d-d3b6-5077-8ec1-aa1247fe3447
-- title:
--   Grid: rk eq
-- statement:
--   The Grid construction uses the rk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NodeYPredEqChainVertexAtRowZeroLast.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NodeYPredEqChainVertexAtRowZeroLast.lean#L62-L63

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
open GlobalTheory.SignedHC
variable {D : D7}
variable (D)

theorem GlobalTheory.Grid.rk_eq (τ : D.what₂.Tau) (i j : ℕ) :
    rkV D i j = (grid D τ).rankD i j ∧ rkP D i = (grid D τ).rankP i ∧ rkX D j = (grid D τ).rankX j := by sorry
