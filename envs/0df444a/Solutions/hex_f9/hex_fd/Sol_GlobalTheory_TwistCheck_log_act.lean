-- Prove2me | solution 1 for GlobalTheory.TwistCheck.log_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:54:47.874457+00:00
-- url     : https://prove2.me/submissions/7565101d-80af-4089-805a-8b9f188e6151

import Mathlib
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_TwistCheck_additive_eq
import Theorems.hex_1b.hex_1a.Thm_GlobalTheory_TwistCheck_cc_pderiv
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_3d.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_addPt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_30.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_om
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_6e.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czFF
import Theorems.hex_25.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czX
import Theorems.hex_37.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czY
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_bd.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logOf_add
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev
import Theorems.hex_80.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_logOf
import Theorems.hex_c3.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pt_apply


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
open GlobalTheory GlobalTheory.TwistCheck
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.LogPf
open Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
namespace GlobalTheory.TwistCheck
theorem _root_.solution {O : Type} [CommRing O] (G : FGLaw S d) (A : OAct O G) (a : O) (i : Fin d) :
    ev (n := 1) ![A.act a] (logOf G i) = ∑ j, C (dLin (A.act a) i j) * logOf G j := by
  have hA : CZ (![A.act a] : Fin 1 → Pt S 1 d) := CZ.cons (A.const a) CZ.nil
  have hc : ∀ l : Fin 2, ∀ c, constantCoeff (comp1 (A.act a) (pt S (n := 2) d l) c) = 0 := fun l c => by
    rw [comp1, cc_ev (CZ.cons (cc_pt l) CZ.nil)]; exact A.const a c
  have hP : CZ (![comp1 (A.act a) (pt S (n := 2) d 0), comp1 (A.act a) (pt S d 1)] : Fin 2 → Pt S 2 d) :=
    CZ.cons (hc 0) (CZ.cons (hc 1) CZ.nil)
  have hadd : ev (n := 2) ![G.F] (ev (n := 1) ![A.act a] (logOf G i)) =
      ev (n := 2) ![pt S d 0] (ev (n := 1) ![A.act a] (logOf G i)) +
        ev (n := 2) ![pt S d 1] (ev (n := 1) ![A.act a] (logOf G i)) := by
    have h := congrArg (ev (n := 2) ![comp1 (A.act a) (pt S (n := 2) d 0), comp1 (A.act a) (pt S d 1)]) (logOf_add G i)
    rw [ev_add hP, ev_ev hP (czFF G), ev_ev hP czX, ev_ev hP czY] at h
    rw [ev_ev (czFF G) hA, ev_ev czX hA, ev_ev czY hA]
    convert h using 2
    · funext j c
      fin_cases j
      have := congrFun (A.hom a) c
      simp only [comp1] at this
      rw [addPt] at this
      exact this
    · congr 1; funext j c; fin_cases j; simp [pt_apply, ev_X hP, comp1]
    · congr 1; funext j c; fin_cases j; simp [pt_apply, ev_X hP, comp1]
  rw [additive_eq G _ hadd]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [pderiv_ev hA, Fintype.sum_prod_type, Fin.sum_univ_one, map_sum]
  have hO : ∀ c, constantCoeff (Om G i c) = if i = c then 1 else 0 := fun c => by
    have := congrFun (congrFun (cc_om G) i) c
    simpa [Matrix.one_apply] using this
  simp only [map_mul, cc_ev hA, pderiv_logOf, hO, cc_pderiv]
  simp [dLin]
end GlobalTheory.TwistCheck
