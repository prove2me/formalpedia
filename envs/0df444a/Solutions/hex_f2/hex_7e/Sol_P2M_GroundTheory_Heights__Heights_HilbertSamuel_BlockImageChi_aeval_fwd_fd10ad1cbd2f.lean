-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_fwd_fd10ad1cbd2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:27:53.911496+00:00
-- url     : https://prove2.me/submissions/2c8f7efd-171e-4177-bc45-e23f5fb62ab4

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_f8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_eq_zero_of_mem_63211e577a04
import Theorems.hex_48.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_back_fwd_sub_mem_0e8a046be521
import Theorems.hex_f7.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_back_f318c9a4255d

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix (Fin r)) ℤ}
  {x : Ix (Fin r) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
theorem _root_.solution (h : IsBlockImage y k₀ M N x) {f : MRing ι} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) :
    aeval x (fwd k₀ N f) = aeval y f := by
  have h0 := aeval_eq_zero_of_mem (back_fwd_sub_mem h hf)
  rw [map_sub, sub_eq_zero, aeval_back h] at h0
  exact h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
