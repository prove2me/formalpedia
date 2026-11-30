-- Prove2me | Theorems.hex_48.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isMultiHomogIdeal_of_mem_minimalPrimes_f6f94f175699
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isMultiHomogIdeal_of_mem_minimalPrimes_f6f94f175699
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:41.097948+00:00
-- url     : https://prove2.me/theorems/489766cb-3ce3-5f89-bec4-f30bbf028cc7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Multi Homog Ideal of mem minimal Primes f6f94f175699: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Multi Ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Multi Homog Ideal of mem minimal Primes f6f94f175699 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Multi Homog Ideal of mem minimal Primes f6f94f175699 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L76-L79

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isMultiHomogIdeal_of_mem_minimalPrimes_f6f94f175699 {J W : Ideal (MRingOver S ι)} (hJ : IsMultiHomogIdeal J)
    (hW : W ∈ J.minimalPrimes) : IsMultiHomogIdeal W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearCover».«isMultiHomogIdeal_of_mem_minimalPrimes» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isMultiHomogIdeal_of_mem_minimalPrimes_f6f94f175699
