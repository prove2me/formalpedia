-- Prove2me | Theorems.hex_1d.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockGram_eq_b69c7ce35372
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockGram_eq_b69c7ce35372
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:24.900514+00:00
-- url     : https://prove2.me/theorems/1d8a85cc-23cd-526e-b63f-6567473db679
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block Gram eq b69c7ce35372: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block Gram eq b69c7ce35372
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block Gram eq b69c7ce35372 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block Gram eq b69c7ce35372 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L166-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L166-L177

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockGram_eq_b69c7ce35372 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (k l : Fin r) :
    blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) k l =
      (1 / 2) * ((∫ x, pairRe d.A n (f k) (f l) (blockPt d x) ∂d.dV) +
        ∫ x, pairRe d.A n (f k) (f l) (conjPt (blockPt d x)) ∂d.dV) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«blockGram_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockGram_eq_b69c7ce35372
