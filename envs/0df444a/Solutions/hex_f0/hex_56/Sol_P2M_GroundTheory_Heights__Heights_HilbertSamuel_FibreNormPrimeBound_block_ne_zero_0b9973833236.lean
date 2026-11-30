-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_block_ne_zero_0b9973833236
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:16:23.239607+00:00
-- url     : https://prove2.me/submissions/348354ef-6edd-4626-b40a-4a174dbb244a

import Mathlib
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPrimeBound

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace FibreNormPrimeBound
theorem _root_.solution {y : (Σ k, ι k) → Ω} {e : K → ℕ} {f : MRing ι}
    (he : ∀ k, 1 ≤ e k) (hf : IsMultiHomog f e) (hy : aeval y f ≠ 0) (k : K) : ∃ i, y ⟨k, i⟩ ≠ 0 := by
  by_contra h
  push Not at h
  apply hy
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  have hsum : ∑ i, m ⟨k, i⟩ ≠ 0 := by rw [hf m hm k]; exact (Nat.one_le_iff_ne_zero.mp (he k))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨k, i⟩) ?_)
  rw [h i, zero_pow hi]
end FibreNormPrimeBound
end GroundTheory.Heights₂.Heights.HilbertSamuel
