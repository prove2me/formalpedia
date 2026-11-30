-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.cut_sides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:48.167651+00:00
-- url     : https://prove2.me/submissions/ede39289-9358-40bd-ac5a-8dadafa487d2

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {x x' a b y : ℝ} (hmin : min (-x) (-x') < a) (hmax : b < max (-x) (-x')) (hy : y ∈ Set.Icc a b)
    (hd : 2 ≤ |y + x| ∧ 2 ≤ |y + x'|) : 2 ≤ y + max x x' ∧ y + min x x' ≤ -2 := by
  obtain ⟨hya, hyb⟩ := hy
  obtain ⟨h1, h2⟩ := hd
  rcases le_total x x' with hx | hx
  · rw [max_eq_right hx, min_eq_left hx]
    rw [min_eq_right (neg_le_neg hx)] at hmin
    rw [max_eq_left (neg_le_neg hx)] at hmax
    rcases le_abs'.mp h1 with h | h <;> rcases le_abs'.mp h2 with h' | h' <;> constructor <;> linarith
  · rw [max_eq_left hx, min_eq_right hx]
    rw [min_eq_left (neg_le_neg hx)] at hmin
    rw [max_eq_right (neg_le_neg hx)] at hmax
    rcases le_abs'.mp h1 with h | h <;> rcases le_abs'.mp h2 with h' | h' <;> constructor <;> linarith
end Formalism.MainNotions.BesselShellMomentBounds
