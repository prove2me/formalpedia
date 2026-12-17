-- Prove2me | Theorems.hex_06.hex_22.Thm_GlobalTheory_TautGt_kU_zero
-- name    : GlobalTheory.TautGt.kU_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:43:39.67494+00:00
-- url     : https://prove2.me/theorems/06221db6-47b1-54b9-834a-4c69077d713f
-- title:
--   Taut Gt: k U zero
-- statement:
--   The Taut Gt construction uses the k U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTautologicalPointTorusExtension.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTautologicalPointTorusExtension.lean#L108-L112

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_fe.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAdditiveCubicalStructureStatement
import Definitions.hex_9d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxesStatement
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalPointTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TautGt

theorem GlobalTheory.TautGt.kU_zero {V : Type} [CommRing V] [IsDomain V] {r : ℕ} {I : Type} [Fintype I] (s : I → V) (hs : ∀ i, s i ≠ 0)
    (ε : I → LinearMap.BilinForm ℤ (Fin r → ℤ)) (F : Type) [Field F] [Algebra (FractionRing V) F]
    (a : Fin r → ℤ) : kU s hs ε F 0 a = 1 := by sorry
