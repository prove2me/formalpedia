-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.ad_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:15:52.483572+00:00
-- url     : https://prove2.me/submissions/202ca520-04fa-4ef6-8643-144104d0dc06

import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_58.hex_16.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_sub__6279a8cf8e49
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_e1.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VP_toK_eq
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_49.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_VP_compose_one_action_eq_actAt
import Theorems.hex_fa.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_VP_pair_subst_coordinate
import Theorems.hex_3b.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_pt
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_e7.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_h
import Theorems.hex_14.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
variable {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
  (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
include ha hb
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (x : O) :
    MvPowerSeries.subst (P2 a b) (Y.B.ad x) = mvExp (hAt Y (actAt Y x a) b - hAt Y a (actAt Y (star x) b)) := by
  obtain ⟨-, -, -, -, -, had⟩ := Y.gauge
  have hx := had x
  rw [toK_eq, compose_one_action_eq_actAt Y x, compose_one_action_eq_actAt Y (star x)] at hx
  have hA0 : ∀ i, MvPowerSeries.constantCoeff (actAt Y x (pt C dd 0) i : PS C 2 dd) = 0 :=
    cc_actAt Y x (cc_pt (n := 2) 0)
  have hA1 : ∀ i, MvPowerSeries.constantCoeff (actAt Y (star x) (pt C dd 1) i : PS C 2 dd) = 0 :=
    cc_actAt Y (star x) (cc_pt (n := 2) 1)
  have hQ1 : ∀ q, MvPowerSeries.constantCoeff (P2 (actAt Y x (pt C dd 0)) (pt C dd 1) q : PS C 2 dd) = 0 :=
    constantCoeff_pair_substitution hA0 (cc_pt (n := 2) 1)
  have hQ2 : ∀ q, MvPowerSeries.constantCoeff (P2 (pt C dd 0) (actAt Y (star x) (pt C dd 1)) q : PS C 2 dd) = 0 :=
    constantCoeff_pair_substitution (cc_pt (n := 2) 0) hA1
  have e1 : MvPowerSeries.subst (P2 a b) (ev ![actAt Y x (pt C dd 0), pt C dd 1] Y.h) = hAt Y (actAt Y x a) b := by
    rw [eval_two_points_eq_subst (m := 2) _ _ _ rfl, VP.subst_subst hQ1 (constantCoeff_pair_substitution ha hb)]
    unfold hAt
    congr 1
    funext q
    rcases q with ⟨i, k⟩
    fin_cases i
    · show MvPowerSeries.subst (P2 a b) (actAt Y x (pt C dd 0) k) = actAt Y x a k
      rw [actAt_pt Y ha hb]
      rfl
    · show MvPowerSeries.subst (P2 a b) (pt C dd 1 k) = b k
      rw [pair_subst_coordinate ha hb]
      rfl
  have e2 : MvPowerSeries.subst (P2 a b) (ev ![pt C dd 0, actAt Y (star x) (pt C dd 1)] Y.h) =
      hAt Y a (actAt Y (star x) b) := by
    rw [eval_two_points_eq_subst (m := 2) _ _ _ rfl, VP.subst_subst hQ2 (constantCoeff_pair_substitution ha hb)]
    unfold hAt
    congr 1
    funext q
    rcases q with ⟨i, k⟩
    fin_cases i
    · show MvPowerSeries.subst (P2 a b) (pt C dd 0 k) = a k
      rw [pair_subst_coordinate ha hb]
      rfl
    · show MvPowerSeries.subst (P2 a b) (actAt Y (star x) (pt C dd 1) k) = actAt Y (star x) b k
      rw [actAt_pt Y ha hb]
      rfl
  have hcc : MvPowerSeries.constantCoeff (ev ![actAt Y x (pt C dd 0), pt C dd 1] Y.h -
      ev ![pt C dd (0 : Fin 2), actAt Y (star x) (pt C dd (1 : Fin 2))] Y.h) = 0 := by
    rw [map_sub, eval_two_points_eq_subst (m := 2) _ _ _ rfl, eval_two_points_eq_subst (m := 2) _ _ _ rfl, VP.cc_subst hQ1 (cc_h Y),
      VP.cc_subst hQ2 (cc_h Y), sub_zero]
  rw [hx, expS_eq _ hcc, subst_exp (constantCoeff_pair_substitution ha hb) hcc, subst_sub' (constantCoeff_pair_substitution ha hb), e1, e2]
end Formalism.L2.FormalSeriesBounds.VP
