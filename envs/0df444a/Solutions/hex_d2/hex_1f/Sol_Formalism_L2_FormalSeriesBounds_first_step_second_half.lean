-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.first_step_second_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:37:33.936908+00:00
-- url     : https://prove2.me/submissions/d7387e2d-56a0-47f4-bda3-3cd9821bb27b

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_bd.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mm_A_ndvd
import Theorems.hex_89.hex_f4.Thm_P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806
import Theorems.hex_75.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_frobTw_sub
import Theorems.hex_a0.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_eval_commutes_frobenius_twist
import Theorems.hex_67.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_integral_eval_single
import Theorems.hex_ac.hex_47.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_maximal_eval_single
import Theorems.hex_c6.hex_64.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_cobd_eq
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_df.hex_44.Thm_Formalism_L2_FormalSeriesBounds_InL_sub
import Theorems.hex_35.hex_df.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_add
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_neg
import Theorems.hex_16.hex_85.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_sub
import Theorems.hex_22.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_coeff_frobTw
import Theorems.hex_fb.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_ge_of_pow
import Theorems.hex_41.hex_4f.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_intS_frobTw
import Theorems.hex_d3.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_of_frobTw
import Theorems.hex_6f.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_smul_divl
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence ZeroPointGroupLaw
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : FirstStepSecondHalfCondition := by
  intro C _ _ V hac dd G hF A c hA hc hlin hfe
  have := hac
  have hl := V.l_prime.pos
  have hroot : ∀ ν : Fin 1 × Fin dd →₀ ℕ, ∃ y : C, y ^ V.l = MvPowerSeries.coeff (V.l • ν) A :=
    fun ν => IsAlgClosed.exists_pow_nat_eq _ hl
  choose b hb using hroot
  let B : PS C 1 dd := fun ν => b ν
  have hBc : ∀ ν, MvPowerSeries.coeff ν B = b ν := fun ν => rfl
  have hB : IntS V B := fun ν => by
    rw [hBc]
    exact ge_of_pow (by rw [hb]; exact hA _)
  refine ⟨B, hB, ?_⟩
  have hpt0 : ∀ i, IntS V (pt C (n := 2) dd 0 i) := fun i => intS_X _
  have hpt1 : ∀ i, IntS V (pt C (n := 2) dd 1 i) := fun i => intS_X _

  have hN : MMS V (A - frobTw V.l B) := by
    intro μ
    rw [map_sub, coeff_frobTw]
    split_ifs with hdiv
    · rw [hBc, hb, smul_divl hdiv, sub_self]
      exact mm_zero
    · rw [sub_zero]
      exact mm_A_ndvd G hF hA hc hlin hfe μ hdiv
  have hFB : IntS V (frobTw V.l B) := intS_frobTw hB

  have hdN : MMS V (cobd G.F A - cobd G.F (frobTw V.l B)) := by
    rw [cobd_eq G, cobd_eq G]
    have e : ev (n := 2) ![G.F] A - ev (n := 2) ![pt C dd 0] A - ev (n := 2) ![pt C dd 1] A -
        (ev (n := 2) ![G.F] (frobTw V.l B) - ev (n := 2) ![pt C dd 0] (frobTw V.l B) -
          ev (n := 2) ![pt C dd 1] (frobTw V.l B)) =
        ev (n := 2) ![G.F] (A - frobTw V.l B) - ev (n := 2) ![pt C dd 0] (A - frobTw V.l B) -
          ev (n := 2) ![pt C dd 1] (A - frobTw V.l B) := by
      rw [ev_sub (z0_1 _ G.const), ev_sub (z0_1 _ (z0_pt 0)), ev_sub (z0_1 _ (z0_pt 1))]
      ring
    rw [e]
    exact ((maximal_eval_single G.const hF hN).sub (maximal_eval_single (z0_pt 0) hpt0 hN)).sub (maximal_eval_single (z0_pt 1) hpt1 hN)

  have hx1 := integral_eval_single G.const hF hB
  have hx2 := integral_eval_single (z0_pt 0) hpt0 hB
  have hx3 := integral_eval_single (z0_pt 1) hpt1 hB
  have hdF : MMS V (cobd G.F (frobTw V.l B) - frobTw V.l (cobd G.F B)) := by
    rw [cobd_eq G, cobd_eq G]
    have t1 := eval_commutes_frobenius_twist G.const hF hB
    have t2 := eval_commutes_frobenius_twist (z0_pt 0) hpt0 hB
    have t3 := eval_commutes_frobenius_twist (z0_pt 1) hpt1 hB
    have s1 := mms_frobTw_sub (intS_sub' hx1 hx2) hx3
    have s2 := mms_frobTw_sub hx1 hx2
    have e : ev (n := 2) ![G.F] (frobTw V.l B) - ev (n := 2) ![pt C dd 0] (frobTw V.l B) -
          ev (n := 2) ![pt C dd 1] (frobTw V.l B) -
        frobTw V.l (ev (n := 2) ![G.F] B - ev (n := 2) ![pt C dd 0] B - ev (n := 2) ![pt C dd 1] B) =
        (ev (n := 2) ![G.F] (frobTw V.l B) - frobTw V.l (ev (n := 2) ![G.F] B)) -
          (ev (n := 2) ![pt C dd 0] (frobTw V.l B) - frobTw V.l (ev (n := 2) ![pt C dd 0] B)) -
          (ev (n := 2) ![pt C dd 1] (frobTw V.l B) - frobTw V.l (ev (n := 2) ![pt C dd 1] B)) -
          (frobTw V.l (ev (n := 2) ![G.F] B - ev (n := 2) ![pt C dd 0] B) -
            (frobTw V.l (ev (n := 2) ![G.F] B) - frobTw V.l (ev (n := 2) ![pt C dd 0] B))) -
          (frobTw V.l (ev (n := 2) ![G.F] B - ev (n := 2) ![pt C dd 0] B - ev (n := 2) ![pt C dd 1] B) -
            (frobTw V.l (ev (n := 2) ![G.F] B - ev (n := 2) ![pt C dd 0] B) -
              frobTw V.l (ev (n := 2) ![pt C dd 1] B))) := by ring
    rw [e]
    exact (((t1.sub t2).sub t3).sub s2).sub s1
  have hcB : IntS V (cobd G.F B) := by
    rw [cobd_eq G]
    exact intS_sub' (intS_sub' hx1 hx2) hx3
  have hFc : MMS V (frobTw V.l c - frobTw V.l (cobd G.F B)) := by
    have e : frobTw V.l c - frobTw V.l (cobd G.F B) =
        -(cobd G.F A - frobTw V.l c) + (cobd G.F A - cobd G.F (frobTw V.l B)) +
          (cobd G.F (frobTw V.l B) - frobTw V.l (cobd G.F B)) := by ring
    rw [e]
    exact (((show MMS V (cobd G.F A - frobTw V.l c) from hfe).neg).add hdN).add hdF
  have hFd : MMS V (frobTw V.l (c - cobd G.F B)) := by
    have e : frobTw V.l (c - cobd G.F B) =
        (frobTw V.l (c - cobd G.F B) - (frobTw V.l c - frobTw V.l (cobd G.F B))) +
          (frobTw V.l c - frobTw V.l (cobd G.F B)) := by ring
    rw [e]
    exact (mms_frobTw_sub hc hcB).add hFc
  exact mms_of_frobTw hFd
end Formalism.L2.FormalSeriesBounds
