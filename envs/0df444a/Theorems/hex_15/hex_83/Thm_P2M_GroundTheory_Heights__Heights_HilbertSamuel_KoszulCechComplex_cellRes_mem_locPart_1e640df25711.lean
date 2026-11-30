-- Prove2me | Theorems.hex_15.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:28.252233+00:00
-- url     : https://prove2.me/theorems/1583d926-0f81-5bc6-91c8-e1d9b49cc883
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res mem loc Part 1e640df25711: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res mem loc Part
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res mem loc Part 1e640df25711 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res mem loc Part 1e640df25711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L42-L55

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711 {V : Ideal (MRingOver S ι)} {J I : ∀ k, Finset (ι k)}
    (h : KH.cellMon S J ≤ KH.cellMon S I) {c : K → ℤ}
    {x : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ V)}
    (hx : x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S J) c) :
    KH.cellRes S (MRingOver S ι ⧸ V) J I x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«cellRes_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711
