-- Prove2me | Theorems.hex_48.hex_7d.Thm_GlobalTheory_Dict_Lift_val_linCombIso
-- name    : GlobalTheory.Dict.Lift.val_linCombIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:44:44.833441+00:00
-- url     : https://prove2.me/theorems/487d31c1-f46c-5950-988e-d4841d2f1cd7
-- title:
--   Lift: val lin Comb Iso
-- statement:
--   The Lift construction uses the val lin Comb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnFibLift.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnFibLift.lean#L60-L70

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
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
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
variable {X Y : Scheme.{0}}

theorem GlobalTheory.Dict.Lift.val_linCombIso {L M : LB X} {K : Type} [Fintype K] [Unique K] (w : LB.Iso L M) (φ : Y ⟶ X)
    (x : Sp ℂ ⟶ Y) (a : M.ι) (j : L.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ (LB.wchart M (fun _ : K => φ) (fun _ => a) ⊓ LB.wchart L (fun _ : K => φ) (fun _ => j))) :
    valAt' x (LB.wchart M (fun _ : K => φ) (fun _ => a) ⊓ LB.wchart L (fun _ : K => φ) (fun _ => j))
      ((LB.linCombIso w (K := K) (fun _ => φ) (fun _ => 1)).s (fun _ => a, fun _ => j)).val =
      valAt' (x ≫ φ) (M.U a ⊓ L.U j) (w.s (a, j)).val := by sorry
