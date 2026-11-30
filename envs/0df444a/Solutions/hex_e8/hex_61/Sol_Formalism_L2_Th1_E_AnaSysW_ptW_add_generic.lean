-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.ptW_add_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:06:41.721225+00:00
-- url     : https://prove2.me/submissions/5ab3c5f1-4197-4cd3-b71d-5e811bf41667

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_a1.hex_a4.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_notMem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_26.hex_01.Thm_Formalism_FG_SolveVAux_P_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_90.Thm_Formalism_L2_Th1_E_AddThm_P_add
import Theorems.hex_f7.hex_fb.Thm_Formalism_L2_Th1_E_AddThm_P_sub_ne
import Theorems.hex_03.hex_26.Thm_Formalism_L2_Th1_E_AddThm_collinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable [DecidableEq ℂ_[l]]
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (s t : ℂ) (hs : s ∉ L.lattice) (ht : t ∉ L.lattice)
    (hp : s + t ∉ L.lattice) (hm : s - t ∉ L.lattice) :
    ptW l L ι W (s + t) = ptW l L ι W s + ptW l L ι W t := by
  have hne := AddThm.P_sub_ne L s t hs ht hp hm
  have hne' : ι (L.weierstrassP s) - ι (L.weierstrassP t) ≠ 0 := by
    rw [← map_sub]
    exact fun h => hne (ι.injective (h.trans (map_zero ι).symm))
  have hd : xc l L ι W s - xc l L ι W t = ι (L.weierstrassP s) - ι (L.weierstrassP t) := by
    simp only [xc]
    ring
  have hx : xc l L ι W s ≠ xc l L ι W t := sub_ne_zero.1 (by rw [hd]; exact hne')
  have hX := congrArg ι (AddThm.P_add L s t hs ht hp hm)
  have hY := congrArg ι (AddThm.collinear L s t hs ht hp)
  simp only [map_pow, map_sub, map_mul, map_add, map_neg, map_div₀, map_ofNat] at hX hY
  rw [ptW_notMem hU s hs, ptW_notMem hU t ht, ptW_notMem hU _ hp,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have e1 : xc l L ι W (s + t) =
      W.toAffine.addX (xc l L ι W s) (xc l L ι W t)
        (W.toAffine.slope (xc l L ι W s) (xc l L ι W t) (yc l L ι W s) (yc l L ι W t)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, hd]
    simp only [WeierstrassCurve.Affine.addX, xc, yc, WeierstrassCurve.b₂]
    rw [hX]
    field_simp
    ring
  have e2 : yc l L ι W (s + t) =
      W.toAffine.addY (xc l L ι W s) (xc l L ι W t) (yc l L ι W s)
        (W.toAffine.slope (xc l L ι W s) (xc l L ι W t) (yc l L ι W s) (yc l L ι W t)) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← e1,
      WeierstrassCurve.Affine.slope_of_X_ne hx, hd]
    simp only [WeierstrassCurve.Affine.negY, xc, yc]
    field_simp
    linear_combination 144 * hY
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨e1, e2⟩
end Formalism.L2.Th1.E.AnaSysW
