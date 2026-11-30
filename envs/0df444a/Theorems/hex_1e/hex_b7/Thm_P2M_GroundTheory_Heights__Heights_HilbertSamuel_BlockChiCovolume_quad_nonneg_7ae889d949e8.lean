-- Prove2me | Theorems.hex_1e.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_quad_nonneg_7ae889d949e8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_quad_nonneg_7ae889d949e8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:57.758856+00:00
-- url     : https://prove2.me/theorems/1eb74110-df45-53e1-9953-728c44a7517a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume quad nonneg 7ae889d949e8: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume quad nonneg 7ae889d949e8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume quad nonneg 7ae889d949e8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume quad nonneg 7ae889d949e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L24-L34

import Mathlib
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_40.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockChiCovolume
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Matrix SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockChiCovolume
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_quad_nonneg_7ae889d949e8 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (a : Fin r → ℝ) :
    0 ≤ a ⬝ᵥ (blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) *ᵥ a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockChiCovolume».«quad_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_quad_nonneg_7ae889d949e8
