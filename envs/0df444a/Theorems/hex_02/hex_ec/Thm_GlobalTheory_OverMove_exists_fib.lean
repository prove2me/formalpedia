-- Prove2me | Theorems.hex_02.hex_ec.Thm_GlobalTheory_OverMove_exists_fib
-- name    : GlobalTheory.OverMove.exists_fib
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:08:02.67576+00:00
-- url     : https://prove2.me/theorems/02ecb325-9a61-4974-9256-8e29aafa4364
-- title:
--   Over Move: exists fib
-- statement:
--   The Over Move construction uses the exists fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L167-L174

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S₂ T : Scheme.{0}}
variable {D : Datum H} {l l₂ : Level H} {Xo : Moduli D l} {Xo₂ : Moduli D l₂}

theorem GlobalTheory.OverMove.exists_fib {s : T ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s} {z : T ⟶ Xo.X} (p : ObjMap o Xo.univ z)
    {r : Xo₂.X ⟶ Xo.X} {m : SABMap Xo₂.univ.t Xo.univ.t r} (hm : Lev m) {x : T ⟶ Xo₂.X} (hz : x ≫ r = z) :
    ∃ n : SABMap o.t Xo₂.univ.t x, n.φ ≫ m.φ = p.toSABMap.φ ∧ Fib o n := by sorry
