-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartGram_sum_neg_one_pow_card_pow_f7e1a9601f23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T02:36:33.780357+00:00
-- url     : https://prove2.me/submissions/c142d2bb-59cc-4c33-94b7-be0eb0b0a0bd

import Mathlib
import Definitions.hex_9f.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsSemipositiveOn
import Definitions.hex_dc.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ChartGramPolar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset
open ReciprocityTheory.ChartRestriction.G.Geo (mixedDisc)
namespace GroundTheory.Heights₂.Heights
namespace ChartGram
theorem _root_.solution (D : ℕ) :
    ∑ S : Finset (Fin D), (-1 : ℂ) ^ (D - S.card) * (S.card : ℂ) ^ D = D.factorial := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1 : ℂ)) (fun r : ℂ => r ^ D) D 0
  rw [fwdDiff_iter_eq_factorial] at h1
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := fun m => (-1 : ℂ) ^ (D - m) * (m : ℂ) ^ D)]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h2 : ((D.factorial : ℂ → ℂ) 0) = (D.factorial : ℂ) := rfl
  rw [← h2, h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [zsmul_eq_mul, nsmul_eq_mul]
  ring
end ChartGram
end GroundTheory.Heights₂.Heights
