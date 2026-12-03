-- Prove2me | Theorems.hex_21.hex_59.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:56:22.125155+00:00
-- url     : https://prove2.me/theorems/21597b64-470d-59ba-a972-ef60b3dd0b79
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone lift Old 6c9ccf548a2b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone lift Old 6c9ccf548a2b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Norm eval Cone lift Old 6c9ccf548a2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/FiniteTwistsDegreeFormOfFirst.lean#L19-L22

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b (D : GroundTheory.Heights₂.Heights.AddBlockData P) (w : Cone D.extSizes ℂ)
    (f : MvPolynomial (Coord n) ℤ) : evalCone w (D.liftOld f) = evalCone (D.basePart₂ w) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SectionNorm».«evalCone_liftOld» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b
