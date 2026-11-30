-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:34:33.446131+00:00
-- url     : https://prove2.me/submissions/b481157e-9535-4ba8-8c3a-c0cc6c14d4c7

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_addOf
import Theorems.hex_47.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Kill_no_constant_evaluation_triple
import Theorems.hex_06.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_pt_ne
import Theorems.hex_7c.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Kill_evaluation_zero_first_variable
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Kill_dxFirst
import Theorems.hex_9f.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Kill_dxFrob
import Theorems.hex_8c.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Kill_evaluation_zero_composition_invariant
import Theorems.hex_70.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Kill_dxV
import Theorems.hex_e5.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_addOf
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_56.hex_23.Thm_GlobalTheory_DerivEndo_ev_add
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_fe.hex_11.Thm_PositivityTheory_HtPt_Cb_d1
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_0f.hex_41.Thm_PositivityTheory_HtPt_Cb_d3
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_17.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_add
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution {p : ℕ} (hp : p ≠ 0) (F : Fin d → PS R 2 d) (hF : ∀ i, constantCoeff (F i) = 0) (u : Fin d → R)
    (g : PS R 2 d) (ph φ : PS R 3 d) (V : Pt R 1 d) (hV : ∀ i, constantCoeff (V i) = 0)
    (hu : (lin V 1).mulVec u = 0) (hg : ev (n := 1) ![0, pt R d 0] g = 1)
    (hph : ev (n := 2) ![0, pt R d 0, pt R d 1] ph = 1)
    (hid : ev (n := 3) ![pt R d 0, pt R d 1] g * ev (n := 3) ![pt R d 0, pt R d 2] g *
        ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] ph =
      ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] φ *
        ev (n := 3) ![pt R d 0, addOf F (pt R d 1) (pt R d 2)] g) :
    ev (n := 2) ![pt R d 0] (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) +
        ev (n := 2) ![pt R d 1] (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
          (∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1] (pderiv R ((0 : Fin 3), i) φ)) +
        ev (n := 2) ![addOf F (pt R d 0) (pt R d 1)]
          (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) := by
  let Dl : PS R 3 d → PS R 2 d := fun h =>
    ∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1] (pderiv R ((0 : Fin 3), i) h)
  have leib : ∀ a b : PS R 3 d, Dl (a * b) =
      ev (n := 2) ![0, pt R d 0, pt R d 1] a * Dl b + ev (n := 2) ![0, pt R d 0, pt R d 1] b * Dl a := by
    intro a b
    simp only [Dl, Derivation.leibniz, smul_eq_mul, GlobalTheory.DerivEndo.ev_add no_constant_evaluation_triple,
      GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have p1 : ∀ i l, pderiv R ((0 : Fin 3), i) (pt R d (1 : Fin 3) l : PS R 3 d) = 0 :=
    fun i l => pd_pt_ne (by simp)
  have p2 : ∀ i l, pderiv R ((0 : Fin 3), i) (pt R d (2 : Fin 3) l : PS R 3 d) = 0 :=
    fun i l => pd_pt_ne (by simp)
  have cadd : ∀ i, constantCoeff (addOf F (pt R (n := 3) d 1) (pt R d 2) i) = 0 :=
    cc_addOf hF (cc_pt 1) (cc_pt 2)
  have p3 : ∀ i l, pderiv R ((0 : Fin 3), i) (addOf F (pt R (n := 3) d 1) (pt R d 2) l) = 0 := by
    intro i l
    change pderiv R ((0 : Fin 3), i) (ev (n := 3) ![pt R d 1, pt R d 2] (F l)) = 0
    rw [pderiv_ev (noConst_two (cc_pt 1) (cc_pt 2)), Fin.sum_univ_two]
    simp [p1, p2]
  have f1 : (fun l => ev (n := 2) ![0, pt R d 0, pt R d 1] (pt R d (1 : Fin 3) l)) = pt R d 0 :=
    funext fun l => ev_pt no_constant_evaluation_triple 1 l
  have f2 : (fun l => ev (n := 2) ![0, pt R d 0, pt R d 1] (pt R d (2 : Fin 3) l)) = pt R d 1 :=
    funext fun l => ev_pt no_constant_evaluation_triple 2 l
  have f3 : (fun l => ev (n := 2) ![0, pt R d 0, pt R d 1] (addOf F (pt R (n := 3) d 1) (pt R d 2) l)) =
      addOf F (pt R d 0) (pt R d 1) := by
    funext l
    refine (ev_addOf no_constant_evaluation_triple (cc_pt _) (cc_pt _) l).trans ?_
    rw [f1, f2]
  have d1 := dxFirst u g (pt R d 1) (cc_pt 1) (p1 ·)
  have d2 := dxFirst u g (pt R d 2) (cc_pt 2) (p2 ·)
  have d4 := dxFirst u g (addOf F (pt R d 1) (pt R d 2)) cadd p3
  rw [f1] at d1
  rw [f2] at d2
  rw [f3] at d4
  have d3 := dxV u V ph hV hu
  have dQ := dxFrob (R := R) (d := d) hp u φ
  have v1 := evaluation_zero_first_variable g (pt R d 1) (cc_pt 1)
  have v2 := evaluation_zero_first_variable g (pt R d 2) (cc_pt 2)
  have v4 := evaluation_zero_first_variable g (addOf F (pt R d 1) (pt R d 2)) cadd
  rw [hg, ev_one] at v1 v2 v4
  have v3 := evaluation_zero_composition_invariant V hV ph
  rw [hph] at v3
  have vQ := congrArg (ev (n := 2) ![0, pt R d 0, pt R d 1]) hid
  rw [GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple, GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple, GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple,
    v1, v2, v3, v4, _root_.one_mul, _root_.one_mul, _root_.mul_one] at vQ
  have h := congrArg Dl hid
  rw [leib, leib, leib, GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple, v1, v2, v3, v4, ← vQ] at h
  have d1' : Dl (ev (n := 3) ![pt R d 0, pt R d 1] g) = _ := d1
  have d2' : Dl (ev (n := 3) ![pt R d 0, pt R d 2] g) = _ := d2
  have d3' : Dl (ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] ph) = _ := d3
  have d4' : Dl (ev (n := 3) ![pt R d 0, addOf F (pt R d 1) (pt R d 2)] g) = _ := d4
  have dQ' : Dl (ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] φ) = _ := dQ
  rw [d1', d2', d3', d4', dQ'] at h
  linear_combination h
end GlobalTheory.CompanionTheory.Ar.Kill
