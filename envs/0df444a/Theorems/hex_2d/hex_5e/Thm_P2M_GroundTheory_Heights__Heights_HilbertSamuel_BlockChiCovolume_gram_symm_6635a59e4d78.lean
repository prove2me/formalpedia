-- Prove2me | Theorems.hex_2d.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_gram_symm_6635a59e4d78
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_gram_symm_6635a59e4d78
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:58.696132+00:00
-- url     : https://prove2.me/theorems/2d5e4a97-c71c-5b0a-8285-af53db08757c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume gram symm 6635a59e4d78: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume gram symm 6635a59e4d78
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume gram symm 6635a59e4d78 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume gram symm 6635a59e4d78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L17-L22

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_gram_symm_6635a59e4d78 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (k l : Fin r) :
    blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) l k =
      blockGram d n (fun j => map (Int.castRingHom ℚ) (f j)) k l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockChiCovolume».«gram_symm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_gram_symm_6635a59e4d78
