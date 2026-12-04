-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:32:12.287831+00:00
-- url     : https://prove2.me/submissions/df2a366a-e008-4bb1-99dc-c6af6330d8e0

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Theorems.hex_3e.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a
import Theorems.hex_19.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28
import Theorems.hex_05.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventualValue_congr_0f4619b5d0dd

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
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {n : ℕ} (bs : Fin n → K → ℤ) :
    intNum ℂ I.radical bs =
      intNum ℂ (vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})) bs := by
  unfold intNum mixedDiff
  refine eventualValue_congr (foldr_diffStep_eventuallyEq ?_ _)
  filter_upwards [eventually_ge_atTop (1 : K → ℤ)] with m hm
  exact hilbFn_radical_eq_offBlocks I fun k => hm k
end GroundTheory.Heights₂.Heights.HilbertSamuel
