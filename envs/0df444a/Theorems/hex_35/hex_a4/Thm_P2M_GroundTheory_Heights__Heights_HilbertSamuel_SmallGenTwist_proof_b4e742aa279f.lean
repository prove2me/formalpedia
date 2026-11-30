-- Prove2me | Theorems.hex_35.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_proof_b4e742aa279f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_proof_b4e742aa279f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:07.292749+00:00
-- url     : https://prove2.me/theorems/35a46156-ceac-5d3d-8ed1-c05d996b0e3a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist proof b4e742aa279f: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist proof b4e742aa279f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist proof b4e742aa279f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist proof b4e742aa279f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L240-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L240-L242

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Theorems.hex_d0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_proof_67bb824a797b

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_proof_b4e742aa279f : SmallGenTwist.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_proof_b4e742aa279f
