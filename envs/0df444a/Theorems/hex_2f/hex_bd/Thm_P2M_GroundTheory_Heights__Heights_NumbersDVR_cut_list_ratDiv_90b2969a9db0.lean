-- Prove2me | Theorems.hex_2f.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:49.196003+00:00
-- url     : https://prove2.me/theorems/2fbd64f2-7c98-5ba5-bc23-959065499f03
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cut list rat Div 90b2969a9db0: P2 M Ground Theory Heights  Heights Numbers DVR cut list rat Div 90b2969a9db0
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cut list rat Div 90b2969a9db0 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cut list rat Div 90b2969a9db0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L123-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L123-L148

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0 (hC3 : CutByEffectiveDivisor.Statement.{0}) (hϖ : Irreducible ϖ)
    {P : Ideal (MRing ι O)} {b : K → ℤ} {f g : MRing ι O} (hD : IsVerticalDivisor P ϖ b f g)
    {cs ch : K → ℕ} {s h : MRing ι O} (hs : IsMultiHomog s cs) (hh : IsMultiHomog h ch) (hsP : s ∉ P)
    (hhP : h ∉ P)
    (hgen : ∀ H, (divCycle P s H ≠ 0 ∨ divCycle P h H ≠ 0) → (C ϖ : MRing ι O) ∉ H →
      IsVerticalDivisor H ϖ b f g)
    (l : List (K → ℤ)) (hP : IsModelOver P (l.length + 1)) :
    cycEval (fun G => vNumL G ((fun k => (cs k : ℤ) - ch k) :: l)) (ratDiv P f g) =
      cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then vNumL W (b :: l)
        else cycEval (fun G => vNumL G l) (ratDiv W f g)) (ratDiv P s h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cut_list_ratDiv» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_ratDiv_90b2969a9db0
