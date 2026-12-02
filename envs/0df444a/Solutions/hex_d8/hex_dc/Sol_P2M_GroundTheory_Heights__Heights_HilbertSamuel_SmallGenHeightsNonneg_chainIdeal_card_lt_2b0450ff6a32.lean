-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_card_lt_2b0450ff6a32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:41.454407+00:00
-- url     : https://prove2.me/submissions/6bfe20a5-5b8f-4d7a-8514-59635406f6e3

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_79.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_C_851f1436c64d
import Theorems.hex_05.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_comap_card_le_even_4335f8f6ca60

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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V) (hh : IsHorizontal V) :
    chainIdeal V (Fintype.card K) < chainIdeal V (Fintype.card K + 1) := by
  obtain ⟨-, hVm, -⟩ := hV
  rw [chainIdeal, chainIdeal, if_pos le_rfl, if_neg (Nat.not_succ_le_self _)]
  refine lt_of_le_of_ne (comap_card_le_even hVm hh) fun h ↦ ?_
  have h2 : (C (2 : ℤ) : MRing ι) ∈ (Ideal.span {(2 : ℤ)}).comap (constantCoeff : MRing ι →+* ℤ) := by
    rw [Ideal.mem_comap, constantCoeff_C]
    exact Ideal.mem_span_singleton_self 2
  rw [← h, Ideal.mem_comap, killBlocksBelow_C] at h2
  have h0 : (2 : ℤ) ∈ V.comap (C : ℤ →+* MRing ι) := h2
  rw [hh, Ideal.mem_bot] at h0
  exact two_ne_zero h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
