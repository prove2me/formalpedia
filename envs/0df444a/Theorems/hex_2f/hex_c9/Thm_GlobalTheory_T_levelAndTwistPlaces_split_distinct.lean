-- Prove2me | Theorems.hex_2f.hex_c9.Thm_GlobalTheory_T_levelAndTwistPlaces_split_distinct
-- name    : GlobalTheory.T.levelAndTwistPlaces_split_distinct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:11.74083+00:00
-- url     : https://prove2.me/theorems/2fc92d47-07a4-5b17-8331-4b85bb69505f
-- title:
--   T: level And Twist Places split distinct
-- statement:
--   The T construction uses the level And Twist Places split distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelAndTwistPlacesSplitDistinctStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelAndTwistPlacesSplitDistinctStatement.lean#L17-L18

import Mathlib
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelAndTwistPlacesSplitDistinct
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_8e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelAndTwistPlacesSplitDistinctStatement
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levelAndTwistPlaces_split_distinct : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ t : T, Disjoint R.Pg (R.Q t) ∧ Set.InjOn (fun PP : Pl D.host.E => PP.under (𝓞 D.host.F)) ↑(R.Pg ∪ R.Q t) ∧ ∀ PP ∈ R.Pg ∪ R.Q t, (Ideal.primesOver (PP.under (𝓞 D.host.F)).asIdeal (𝓞 D.host.E)).ncard = 2 ∧ Nat.card (kP PP) = Ideal.absNorm (PP.under (𝓞 D.host.F)).asIdeal := by sorry
