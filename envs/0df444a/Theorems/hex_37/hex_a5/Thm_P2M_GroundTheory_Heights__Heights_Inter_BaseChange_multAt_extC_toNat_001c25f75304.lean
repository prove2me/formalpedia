-- Prove2me | Theorems.hex_37.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_multAt_extC_toNat_001c25f75304
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_multAt_extC_toNat_001c25f75304
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:42:56.941448+00:00
-- url     : https://prove2.me/theorems/37a520cc-8a89-41c1-9fa5-e6800d01401a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change mult At ext C to Nat 001c25f75304: P2 M Ground Theory Heights  Heights Inter Base Change mult At ext C to Nat 001c25f75304
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change mult At ext C to Nat 001c25f75304 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change mult At ext C to Nat 001c25f75304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L106-L113

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_multAt_extC_toNat_001c25f75304 {P0 : Ideal (MRing ι ℚ)} [P0.IsPrime] {Z : Ideal (MRing ι ℂ)}
    [Z.IsPrime] (hZ : Z ∈ (extC P0).minimalPrimes) : (NumbersDVR.multAt (extC P0) Z).toNat = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«multAt_extC_toNat» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_multAt_extC_toNat_001c25f75304
