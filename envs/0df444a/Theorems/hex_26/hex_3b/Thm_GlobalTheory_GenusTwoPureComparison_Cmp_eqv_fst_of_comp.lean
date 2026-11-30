-- Prove2me | Theorems.hex_26.hex_3b.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_eqv_fst_of_comp
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.eqv_fst_of_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:33.091613+00:00
-- url     : https://prove2.me/theorems/263b4ccb-f3ac-5e30-9b39-176fd0b19d69
-- title:
--   Cmp: eqv fst of comp
-- statement:
--   The Cmp construction uses the eqv fst of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAicLocalSubring.lean#L54-L61

import Mathlib
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
import Definitions.hex_64.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureMaximalResidueOfAlgClosedStatement
import Definitions.hex_20.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidueStatement
import Definitions.hex_8d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAicLocalSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {R : Type} [CommRing R] (F : Shv R)
variable {X Y W S : Scheme.{0}} (p : X ⟶ S) (d : Y ⟶ S) (g : W ⟶ Y)

theorem GlobalTheory.GenusTwoPureComparison.Cmp.eqv_fst_of_comp (h1 : Eqv R (sch.map (pullback.fst (pullback.snd p d) g)) F)
    (h2 : Eqv R (sch.map (pullback.fst p (g ≫ d))) F) : Eqv R (sch.map (pullback.fst p d)) F := by sorry
