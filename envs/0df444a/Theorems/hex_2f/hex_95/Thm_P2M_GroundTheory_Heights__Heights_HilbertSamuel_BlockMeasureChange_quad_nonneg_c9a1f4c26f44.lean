-- Prove2me | Theorems.hex_2f.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_nonneg_c9a1f4c26f44
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_nonneg_c9a1f4c26f44
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:03.940827+00:00
-- url     : https://prove2.me/theorems/2f95b4d4-2038-5316-a8eb-8373acc1683f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad nonneg c9a1f4c26f44: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad nonneg c9a1f4c26f44
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad nonneg c9a1f4c26f44 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change quad nonneg c9a1f4c26f44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L37-L48

import Mathlib
import Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockMeasureChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory Matrix
  SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_nonneg_c9a1f4c26f44 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (a : Fin r → ℝ) :
    0 ≤ a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockMeasureChange».«quad_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_quad_nonneg_c9a1f4c26f44
