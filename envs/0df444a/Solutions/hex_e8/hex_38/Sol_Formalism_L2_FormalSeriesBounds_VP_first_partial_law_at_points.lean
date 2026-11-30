-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.first_partial_law_at_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:54:05.822203+00:00
-- url     : https://prove2.me/submissions/f85ef9c4-f071-4a34-b4d3-d7c84707d1c8

import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfBiadditiveCross
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_a3.hex_54.Thm_Formalism_L2_FormalSeriesBounds_VP_addAt_subst
import Theorems.hex_37.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VP_addOf_eq
import Theorems.hex_e8.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_addAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_32.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_triple_substitution
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_e1.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VP_toK_eq
import Theorems.hex_b0.hex_af.Thm_Formalism_L2_FormalSeriesBounds_VP_triple_subst_first_coordinate
import Theorems.hex_18.hex_67.Thm_Formalism_L2_FormalSeriesBounds_VP_triple_subst_second_coordinate
import Theorems.hex_3e.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_VP_triple_subst_third_coordinate
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_da.hex_93.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_add__0bf35129255b
import Theorems.hex_58.hex_16.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_sub__6279a8cf8e49


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
variable {a b c : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
  (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0)
include ha hb hc
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution : MvPowerSeries.subst (P3 a b c) Y.B.ph1 =
    mvExp (hAt Y a c + hAt Y b c - hAt Y (addAt Y a b) c) := by
  have h := Y.gauge.ph1
  rw [toK_eq, eval_two_points_eq_subst _ _ _ rfl, eval_two_points_eq_subst _ _ _ rfl, eval_two_points_eq_subst _ _ _ rfl, addOf_eq] at h
  have k0 := cc_pt (C := C) (dd := dd) (0 : Fin 3)
  have k1 := cc_pt (C := C) (dd := dd) (1 : Fin 3)
  have k2 := cc_pt (C := C) (dd := dd) (2 : Fin 3)
  have hcc : MvPowerSeries.constantCoeff (hAt Y (pt C dd (0 : Fin 3)) (pt C dd (2 : Fin 3)) +
      hAt Y (pt C dd (1 : Fin 3)) (pt C dd (2 : Fin 3)) -
      hAt Y (addAt Y (pt C dd (0 : Fin 3)) (pt C dd (1 : Fin 3))) (pt C dd (2 : Fin 3))) = 0 := by
    rw [map_sub, map_add, cc_hAt Y k0 k2, cc_hAt Y k1 k2, cc_hAt Y (cc_addAt Y k0 k1) k2]
    simp
  have h' : Y.B.ph1 = FB.expS C (hAt Y (pt C dd (0 : Fin 3)) (pt C dd (2 : Fin 3)) +
      hAt Y (pt C dd (1 : Fin 3)) (pt C dd (2 : Fin 3)) -
      hAt Y (addAt Y (pt C dd (0 : Fin 3)) (pt C dd (1 : Fin 3))) (pt C dd (2 : Fin 3))) := h
  have hP := constantCoeff_triple_substitution ha hb hc
  rw [h', expS_eq _ hcc, subst_exp hP hcc, subst_sub' hP, subst_add' hP, hAt_subst Y hP k0 k2, hAt_subst Y hP k1 k2,
    hAt_subst Y hP (cc_addAt Y k0 k1) k2, triple_subst_first_coordinate ha hb hc, triple_subst_second_coordinate ha hb hc, triple_subst_third_coordinate ha hb hc]
  congr 3
  funext i
  rw [addAt_subst Y hP k0 k1, triple_subst_first_coordinate ha hb hc, triple_subst_second_coordinate ha hb hc]
end Formalism.L2.FormalSeriesBounds.VP
