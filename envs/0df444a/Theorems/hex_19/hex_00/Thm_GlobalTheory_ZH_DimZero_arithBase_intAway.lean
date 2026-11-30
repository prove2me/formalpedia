-- Prove2me | Theorems.hex_19.hex_00.Thm_GlobalTheory_ZH_DimZero_arithBase_intAway
-- name    : GlobalTheory.ZH.DimZero.arithBase_intAway
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:49.149351+00:00
-- url     : https://prove2.me/theorems/190058f6-547b-566e-8305-7a3386f82f8a
-- title:
--   Dim Zero: arith Base int Away
-- statement:
--   The Dim Zero construction uses the arith Base int Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsPrimitiveRootPadicInt.lean#L389-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsPrimitiveRootPadicInt.lean#L389-L396

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_25.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsPrimitiveRootPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.DimZero
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
open NumberField

theorem GlobalTheory.ZH.DimZero.arithBase_intAway (K : Type) [Field K] [NumberField K] : ArithBase (intAway K) K := by sorry
