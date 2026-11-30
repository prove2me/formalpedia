-- Prove2me | Theorems.hex_08.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_divCycle_ne_zero_d5bb0810b8ec
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_divCycle_ne_zero_d5bb0810b8ec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:55:45.976989+00:00
-- url     : https://prove2.me/theorems/08f17cde-6069-411d-ab76-2c4ad48daba6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR v Num L add of div Cycle ne zero d5bb0810b8ec: P2 M Ground Theory Heights  Heights Numbers DVR v Num L add of div Cycle ne zero d5bb0810b8ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR v Num L add of div Cycle ne zero d5bb0810b8ec construction uses the P2 M Ground Theory Heights  Heights Numbers DVR v Num L add of div Cycle ne zero d5bb0810b8ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L60-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L60-L98

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_divCycle_ne_zero_d5bb0810b8ec {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {P : Ideal (MRing ι O)} {e : ℕ} (hP : IsModelOver P (e + 1))
    {c : K → ℕ} {s : MRing ι O} (hs : IsMultiHomog s c) {W : Ideal (MRing ι O)}
    (hW : divCycle P s W ≠ 0) (hϖW : (C ϖ : MRing ι O) ∈ W) (a₁ a₂ : K → ℤ) (l : List (K → ℤ))
    (hl : e ≤ l.length) :
    vNumL W ((a₁ + a₂) :: l) = vNumL W (a₁ :: l) + vNumL W (a₂ :: l) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«vNumL_add_of_divCycle_ne_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_divCycle_ne_zero_d5bb0810b8ec
