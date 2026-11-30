-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.invar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:57:02.324494+00:00
-- url     : https://prove2.me/submissions/f9004354-aaba-4cda-ac6c-0acab758489b

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_25.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_pair
import Theorems.hex_a1.hex_40.Thm_Formalism_L2_FormalSeriesBounds_LogEx_group_law_zero_right
import Theorems.hex_f0.hex_6c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_ev_Mm
import Theorems.hex_29.hex_d2.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_and_point
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_c5.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constant_zero_first_two_points
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_29.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_first
import Theorems.hex_7e.hex_73.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_last
import Theorems.hex_3d.hex_33.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_middle
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_e5.hex_be.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_killE
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_d3.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_first_two
import Theorems.hex_78.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_of_independent
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
namespace Formalism.L2.FormalSeriesBounds.LogEx
theorem _root_.solution (i k : Fin d) :
    ev (n := 2) ![G.F] (Mm G i k) =
      ∑ l, pderiv C ((1 : Fin 2), l) (G.F i) * ev (n := 2) ![pt C d 1] (Mm G l k) := by
  have hass := G.assoc i
  obtain ⟨A, hA⟩ : ∃ A : Pt C 3 d, A = fun l => ev (n := 3) ![pt C d 0, pt C d 1] (G.F l) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Pt C 3 d, B = fun l => ev (n := 3) ![pt C d 1, pt C d 2] (G.F l) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hass
  have hA0 : ∀ j, constantCoeff (A j) = 0 := fun j => by rw [hA]; exact const_ev (z0_pp 0 1) (G.const j)
  have hB0 : ∀ j, constantCoeff (B j) = 0 := fun j => by rw [hB]; exact const_ev (z0_pp 1 2) (G.const j)
  have h1 := congrArg (pderiv C ((2 : Fin 3), k)) hass
  rw [pderiv_last_eval_of_independent A hA0 k (fun j => by rw [hA]; exact pderiv_last_eval_first_two k (G.F j)) (G.F i), pderiv_eval_pair (constant_zero_first_and_point B hB0)] at h1
  have e0 : ∀ j, pderiv C ((2 : Fin 3), k) ((![pt C d 0, B] : Fin 2 → Pt C 3 d) 0 j) = 0 := fun j => by
    show pderiv C _ (X ((0 : Fin 3), j)) = 0
    exact pderiv_X_of_ne (by simp)
  have e1 : ∀ j, pderiv C ((2 : Fin 3), k) ((![pt C d 0, B] : Fin 2 → Pt C 3 d) 1 j) =
      ev (n := 3) ![pt C d 1, pt C d 2] (pderiv C ((1 : Fin 2), k) (G.F j)) := fun j => by
    show pderiv C _ (B j) = _
    rw [hB]
    exact pderiv_last_eval_of_independent (pt C d 1) (coordinate_point_constantCoeff 1) k (fun j => pderiv_X_of_ne (by simp)) (G.F j)
  rw [Finset.sum_eq_zero (fun j _ => by rw [e0 j, mul_zero]), zero_add,
    Finset.sum_congr rfl (fun j _ => by rw [e1 j])] at h1
  have h2 := congrArg (ev (n := 2) (![pt C d 0, pt C d 1, 0] : Fin 3 → Pt C 2 d)) h1
  have hE3A : ∀ j, ev (n := 2) (![pt C d 0, pt C d 1, 0] : Fin 3 → Pt C 2 d) (A j) = G.F j := fun j => by
    rw [hA]
    show ev _ (ev _ _) = _
    rw [eval_eval_pair (z0_pp 0 1) constant_zero_first_two_points (a' := pt C d 0) (b' := pt C d 1) eval_first_two_points_first eval_first_two_points_middle, eval_points_two]
  have hE3B : ∀ j, ev (n := 2) (![pt C d 0, pt C d 1, 0] : Fin 3 → Pt C 2 d) (B j) = pt C d 1 j := fun j => by
    rw [hB]
    show ev _ (ev _ _) = _
    rw [eval_eval_pair (z0_pp 1 2) constant_zero_first_two_points (a' := pt C d 1) (b' := 0) eval_first_two_points_middle eval_first_two_points_last]
    exact group_law_zero_right G (pt C d 1) (coordinate_point_constantCoeff 1) j
  rw [killE A G.F hA0 hE3A, ← ev_Mm G G.F G.const, ev_sum constant_zero_first_two_points] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ev_mul constant_zero_first_two_points, eval_eval_pair (constant_zero_first_and_point B hB0) constant_zero_first_two_points (a' := pt C d 0) (b' := pt C d 1) eval_first_two_points_first hE3B, eval_points_two,
    eval_eval_pair (z0_pp 1 2) constant_zero_first_two_points (a' := pt C d 1) (b' := 0) eval_first_two_points_middle eval_first_two_points_last, ev_Mm G (pt C d 1) (coordinate_point_constantCoeff 1)]
end Formalism.L2.FormalSeriesBounds.LogEx
