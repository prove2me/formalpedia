-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagDim_sum_single_castLE_817f55e95b1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T04:13:58.109946+00:00
-- url     : https://prove2.me/submissions/6e886cc3-b11d-4e84-839e-575c39a05565

import Mathlib
import Definitions.hex_27.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagDimSt
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagDim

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.FlagDim
variable (F : Type) [Field F] (n : ℕ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.FlagDim
theorem _root_.solution (j : Fin (n - 1)) :
    ∑ i : Fin (j.val + 1), (Pi.single (Fin.castLE (by have := j.2; omega) i : Fin n) 1 : Fin n → ℕ) =
      rowsUpTo n j := by
  have hj := j.2
  funext r
  simp only [Finset.sum_apply, Pi.single_apply, rowsUpTo]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r.val, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      ext
      simp only [Fin.ext_iff, Fin.val_castLE] at h
      simp [h]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    simp only [Fin.ext_iff, Fin.val_castLE] at h
    have := i.2
    omega
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.FlagDim
