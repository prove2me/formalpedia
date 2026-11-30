-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isBiaddBalanced_XX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:03.995419+00:00
-- url     : https://prove2.me/submissions/03d8507b-b71d-49c1-b89b-40479bc792cf

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Theorems.hex_f9.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_ev_XX
import Theorems.hex_68.hex_3f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_expS_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
theorem _root_.solution (ty : Fin d → (O →+* k)) (i j : Fin d)
    (hij : ∀ a, ty i a = ty j (star a)) :
    IsBiaddBalanced (FB.triv (addLaw k d) (diagOAct ty)) k
      (X ((0 : Fin 2), i) * X ((1 : Fin 2), j)) := by
  have hF : (FB.triv (addLaw k d) (diagOAct ty)).FK k = (addLaw k d).F := by
    funext l
    simp [FB.FK, FGLaw.mapF, FB.triv]
  have hA : ∀ a, (FB.triv (addLaw k d) (diagOAct ty)).actK k a = diagAct ty a := by
    intro a
    funext l
    simp [FB.actK, FB.triv, diagOAct]
  refine ⟨?_, ?_, ?_, ?_, fun a => ?_⟩
  · rw [ev_XX _ _ (by simp) (cc_pt 0)]; simp
  · rw [ev_XX _ _ (cc_pt 0) (by simp)]; simp
  · rw [hF, addOf_addLaw _ _ (cc_pt 0) (cc_pt 1), ev_XX _ _ (cc_pt 0) (cc_pt 2),
      ev_XX _ _ (cc_pt 1) (cc_pt 2), ev_XX _ _ (fun l => by simp [pt]) (cc_pt 2), Pi.add_apply,
      add_mul, sub_self, expS_zero]
    simp [FB.triv]
  · rw [hF, addOf_addLaw _ _ (cc_pt 1) (cc_pt 2), ev_XX _ _ (cc_pt 0) (cc_pt 1),
      ev_XX _ _ (cc_pt 0) (cc_pt 2), ev_XX _ _ (cc_pt 0) (fun l => by simp [pt]), Pi.add_apply,
      mul_add, sub_self, expS_zero]
    simp [FB.triv]
  · rw [hA, hA, comp_diagonalAction _ _ _ (cc_pt 0), comp_diagonalAction _ _ _ (cc_pt 1),
      ev_XX _ _ (fun l => by simp [pt]) (cc_pt 1), ev_XX _ _ (cc_pt 0) (fun l => by simp [pt]),
      hij a, mul_left_comm, mul_assoc, sub_self, expS_zero]
    simp [FB.triv]
end GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
