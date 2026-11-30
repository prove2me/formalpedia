-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_wts_of_tuSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:57:54.748941+00:00
-- url     : https://prove2.me/submissions/66368fe2-edbd-4c87-b395-3e4785f95761

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_bc.hex_0a.Thm_Formalism_MainNotions_flipTwoThree_nums_wts_of_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) :
    ∃ Cn₀ : ℝ, ∀ Cn ≥ Cn₀, ∀ cL ≥ (3 : ℝ), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      (∀ u, Nums (Fm.D x i) (Tu (Fm.D x i) u) ((Fm.D x i).host.g 0) ((Fm.D x i).host.g 1) Cn (Fm.L x i).sc.x
        (Fm.L x i).sc.b (cL * (Fm.L x i).sc.L) (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) ∧
      (∀ u, Wts (Fm.D x i) u Cn (Fm.L x i).sc.x (Fm.L x i).sc.b (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) := by
  obtain ⟨x0, h⟩ := hT
  exact nums_wts_of_fam Fm ⟨Fm.CTu, x0, fun x hx i u => (h x hx i).2 u⟩ hDl
end Formalism.MainNotions.flipTwoThree
