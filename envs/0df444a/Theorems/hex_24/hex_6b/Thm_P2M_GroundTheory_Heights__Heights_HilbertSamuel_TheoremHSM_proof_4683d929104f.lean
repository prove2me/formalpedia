-- Prove2me | Theorems.hex_24.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_proof_4683d929104f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_proof_4683d929104f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:21.026134+00:00
-- url     : https://prove2.me/theorems/246b2da6-9c13-5b0a-9dec-058321625cba
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Theorem HSM proof 4683d929104f: P2 M Ground Theory Heights  Heights Hilbert Samuel Theorem HSM proof 4683d929104f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Theorem HSM proof 4683d929104f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Theorem HSM proof 4683d929104f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTheoremHSM.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTheoremHSM.lean#L22-L40

import Mathlib
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_cb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTheoremHSM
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_proof_4683d929104f (h₁ : ReductionToProjective.Statement) (h₂ : HilbertSamuelProjective.Statement)
    (h₃ : ResolutionSupBound.Statement) : TheoremHSM.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TheoremHSM».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_proof_4683d929104f
