-- Prove2me | Theorems.hex_42.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:28.90913+00:00
-- url     : https://prove2.me/theorems/428a270c-de31-5afe-bc09-43a7957b8f86
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi res Chi eq of basis 7417eafde078: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi res Chi eq of basis 7417eafde078
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi res Chi eq of basis 7417eafde078 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi res Chi eq of basis 7417eafde078 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L322-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L322-L334

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078 {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ) {n s : ℕ}
    {b : Fin s → MvPolynomial (Ix κ) ℚ} (hb : IsSecBasis d.x n b) :
    resChi d n = -(1 / 2) * Real.log (resGram d n b).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«resChi_eq_of_basis» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078
