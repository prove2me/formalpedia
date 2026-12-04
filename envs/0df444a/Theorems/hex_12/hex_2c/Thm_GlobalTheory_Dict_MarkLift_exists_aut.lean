-- Prove2me | Theorems.hex_12.hex_2c.Thm_GlobalTheory_Dict_MarkLift_exists_aut
-- name    : GlobalTheory.Dict.MarkLift.exists_aut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:15:25.571684+00:00
-- url     : https://prove2.me/theorems/122cdd01-d2dd-5c27-bc20-62234e2da043
-- title:
--   Mark Lift: exists aut
-- statement:
--   The Mark Lift construction uses the exists aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftMarked.lean#L91-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftMarked.lean#L91-L130

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}

theorem GlobalTheory.Dict.MarkLift.exists_aut {l l₂ : Geo.Tor.Level H} (hd : l.Dvd l₂) {L : Lt E r} {mk mk₂ mk₃ : Dw.La →ₗ[𝓞 E] (Fin r → E)}
    (h : IsMark l L mk) (h₂ : IsMark l₂ L mk₂) (h₃ : IsMark l₂ L mk₃) (o₂ : MarkOver l l₂ L mk mk₂)
    (o₃ : MarkOver l l₂ L mk mk₃) :
    ∃ k : LaMod Dw l₂ ≃ₗ[𝓞 E] LaMod Dw l₂, (∀ a, liftLa k a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)) ∧
      ∀ a ∈ Mfr l₂ • (⊤ : Submodule (𝓞 E) Dw.La), ∃ t ∈ L, mk₃ (liftLa k a) = mk₂ a + l₂.M • t := by sorry
