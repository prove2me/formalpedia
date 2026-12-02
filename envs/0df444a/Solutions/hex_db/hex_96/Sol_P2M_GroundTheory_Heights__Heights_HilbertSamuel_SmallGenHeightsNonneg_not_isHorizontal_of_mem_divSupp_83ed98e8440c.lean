-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_not_isHorizontal_of_mem_divSupp_83ed98e8440c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:58:45.110157+00:00
-- url     : https://prove2.me/submissions/9c6fd81d-eab4-4e53-b326-b36621d238ca

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_2a.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_card_add_one_le_ringKrullDim_505a5bd24bfd
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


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
theorem _root_.solution {W : Ideal (MRing ι)} {A : HermLine ι} {s : MRing ι}
    (hW : IsArithVar W 1) (hs : IsSectionOn W A s) {V : Ideal (MRing ι)} (hV : V ∈ divSupp W s) :
    ¬ IsHorizontal V := by
  intro hh
  obtain ⟨-, hVm, hVh, hdim⟩ := (divSuppArith K ι W 0 A s V hW hs hV).1 hh
  have key := card_add_one_le_ringKrullDim hVm hVh
  rw [hdim, zero_add] at key
  have : Fintype.card K + 1 ≤ Fintype.card K := by exact_mod_cast key
  omega
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
