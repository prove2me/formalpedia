-- Prove2me | Theorems.hex_0f.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:32.445974+00:00
-- url     : https://prove2.me/theorems/0fc61c71-046e-5a80-b937-336759023d08
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel resolution Volume L2 le sqrt two mul f2b620f9ada1: P2 M Ground Theory Heights  Heights Hilbert Samuel resolution Volume L2 le sqrt two mul f2b620f9ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel resolution Volume L2 le sqrt two mul f2b620f9ada1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel resolution Volume L2 le sqrt two mul f2b620f9ada1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTheoremHSM.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTheoremHSM.lean#L13-L20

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1 (d : HSMDatum D Ω κ) (n : ℕ) (f : MvPolynomial (Ix κ) ℤ) :
    resolutionVolumeL2 d n f ≤ Real.sqrt 2 * resolutionSectionL2Norm d n f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«resolutionVolumeL2_le_sqrt_two_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_resolutionVolumeL2_le_sqrt_two_mul_f2b620f9ada1
