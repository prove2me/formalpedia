-- Prove2me | Theorems.hex_34.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:07.77693+00:00
-- url     : https://prove2.me/theorems/3464c643-8b05-5cd8-9ee2-f6d07dab88bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio torus 104f342a7b78: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio torus 104f342a7b78
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio torus 104f342a7b78 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count ratio torus 104f342a7b78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L111-L115

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78 (d : HSMBlockDatum D K ι Ω) {f : MRing ι} {n : ℕ} (hf : IsMultiHomog f (blockDeg d.k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0) :
    ‖eval (fun p => c p.1 * z p) (map (Int.castRingHom ℂ) f)‖ / d.A.h (fun p => c p.1 * z p) ^ n =
      ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«ratio_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78
