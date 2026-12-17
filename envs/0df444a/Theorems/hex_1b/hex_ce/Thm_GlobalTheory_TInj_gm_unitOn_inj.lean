-- Prove2me | Theorems.hex_1b.hex_ce.Thm_GlobalTheory_TInj_gm_unitOn_inj
-- name    : GlobalTheory.TInj.gm_unitOn_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:00:20.994089+00:00
-- url     : https://prove2.me/theorems/1bcec91c-bb80-54a6-9fc4-5066997cae0e
-- title:
--   TInj: gm unit On inj
-- statement:
--   The TInj construction uses the gm unit On inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalCoordsEqOfMatchingData.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalCoordsEqOfMatchingData.lean#L17-L27

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTorusPartEqOfEquivSameLatticeStatement
import Definitions.hex_66.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoComparisonNormalisedGeneratorStatement
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProdZpowSymmetricFormBasisEqStatement
import Definitions.hex_40.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalCoordsEqOfMatchingData
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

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
open GlobalTheory GlobalTheory.TInj

theorem GlobalTheory.TInj.gm_unitOn_inj {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] [Algebra (FractionRing V) F]
    (z : (TF (R := V) F).left) {k₁ k₂ : Fˣ}
    (h : gm (𝟙 (TF (R := V) F).left) z ⊤ (unitOn k₁) = gm (𝟙 (TF (R := V) F).left) z ⊤ (unitOn k₂)) : k₁ = k₂ := by sorry
