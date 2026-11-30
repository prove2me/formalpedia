-- Prove2me | Theorems.hex_16.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:53:01.859448+00:00
-- url     : https://prove2.me/theorems/16b99cb6-8862-4347-8438-1f338f7fc2fd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Closure Pt top 922d9d3c3788: P2 M Ground Theory Heights  Heights Numbers DVR flag Closure Pt top 922d9d3c3788
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Closure Pt top 922d9d3c3788 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Closure Pt top 922d9d3c3788 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L135-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L135-L154

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788 {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*}
    [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ] [Algebra Ω Φ] (y : (Σ k, ι k) → Ω)
    (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E)
    (t : Fin N → Φ) : flagClosurePt y w e φ φ' t N = pairProjCoord y e φ φ' t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagClosurePt_top» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagClosurePt_top_922d9d3c3788
