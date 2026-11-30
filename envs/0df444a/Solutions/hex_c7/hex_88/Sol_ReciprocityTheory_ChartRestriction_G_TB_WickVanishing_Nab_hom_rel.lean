-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab.hom_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T14:12:21.085081+00:00
-- url     : https://prove2.me/submissions/e2dc1ca7-753e-4e98-869c-5b280d15c78f

import Definitions.hex_fe.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FirstDerivativeShiftIntegral
import Definitions.hex_f9.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CoeffActAdd
import Theorems.hex_ff.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_homK
import Theorems.hex_d3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_zero__a29edcfaf6d8
import Theorems.hex_4c.hex_3a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_cc_pderiv__e7c46f068b17
import Theorems.hex_f0.hex_93.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_const_actK__1950e9d409b9
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_16.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cz1
import Theorems.hex_37.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czY
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum
import Theorems.hex_64.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev_zero
import Theorems.hex_f3.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_pt
import Theorems.hex_c3.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pt_apply
import Theorems.hex_4b.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_d2
import Theorems.hex_cd.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_d_F
import Theorems.hex_82.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_d_y
import Theorems.hex_1f.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ezF
import Theorems.hex_7e.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ez_dF
import Theorems.hex_84.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ez_y
import Theorems.hex_eb.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_zero_constant_first_point
import Theorems.hex_26.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_pt_self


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
theorem _root_.solution (B : FB R d O) (a : O) (c b : Fin d) :
    ∑ j, pderiv k ((0 : Fin 1), j) (B.actK k a c) * Jac (lawK k B) j b =
      ∑ j, ev (n := 1) ![B.actK k a] (Jac (lawK k B) c j) * C (dAct k B a j b) := by
  have cP : CZ (![comp1 (B.actK k a) (pt k (n := 2) d 0), comp1 (B.actK k a) (pt k (n := 2) d 1)] : Fin 2 → Pt k 2 d) :=
    CZ.cons (fun l => constantCoeff_ev zero_constant_first_point (const_actK' B a l)) (CZ.cons (fun l => constantCoeff_ev czY (const_actK' B a l)) CZ.nil)
  have cAk : CZ (![B.actK k a] : Fin 1 → Pt k 1 d) := CZ.cons (const_actK' B a) CZ.nil
  have h := congrArg (fun g => ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) g)) (homK B a c)
  beta_reduce at h
  have z0 : ∀ j, pderiv k ((1 : Fin 2), b) (comp1 (B.actK k a) (pt k (n := 2) d 0) j) = 0 := fun j =>
    pderiv_ev_zero zero_constant_first_point _ _ (fun j l => by fin_cases j; simp [pderiv_pt])
  have zA : ∀ j, pderiv k ((1 : Fin 2), b) (comp1 (B.actK k a) (pt k (n := 2) d 1) j) =
      ev (n := 2) ![pt k d 1] (pderiv k ((0 : Fin 1), b) (B.actK k a j)) := fun j => d_y _ b
  have e1 : ∀ g : PS k 2 d, ev (n := 1) ![pt k d 0, 0]
      (ev (n := 2) ![comp1 (B.actK k a) (pt k (n := 2) d 0), comp1 (B.actK k a) (pt k (n := 2) d 1)] g) =
      ev (n := 1) ![B.actK k a] (ev (n := 1) ![pt k d 0, 0] g) := by
    intro g
    rw [ev_ev cz1 cP, ev_ev cAk cz1]
    congr 1
    funext j c
    fin_cases j
    · show ev (n := 1) ![pt k d 0, 0] (ev (n := 2) ![pt k d 0] (B.actK k a c)) = _
      rw [ev_ev cz1 zero_constant_first_point]
      have : (fun j c => ev (n := 1) ![pt k d 0, 0] ((![pt k (n := 2) d 0] : Fin 1 → Pt k 2 d) j c)) =
          (![pt k (n := 1) d 0] : Fin 1 → Pt k 1 d) := by
        funext j c; fin_cases j; simp [pt_apply, ev_X cz1]
      rw [this, gt_ev_pt_self]
      simp [pt_apply, ev_X cAk]
    · show ev (n := 1) ![pt k d 0, 0] (ev (n := 2) ![pt k d 1] (B.actK k a c)) = _
      rw [ez_y, const_actK', map_zero]
      simp [ev_zero' cAk]
  rw [d_F, d2 cP] at h
  simp only [z0, mul_zero, Finset.sum_const_zero, zero_add, zA, ev_sum cz1, ev_mul cz1, ezF, ez_dF, e1, ez_y,
    cc_pderiv'] at h
  rw [h]
  rfl
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
