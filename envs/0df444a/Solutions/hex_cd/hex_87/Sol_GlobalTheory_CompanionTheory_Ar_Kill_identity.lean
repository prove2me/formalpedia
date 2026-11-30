-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:36.628071+00:00
-- url     : https://prove2.me/submissions/1014380c-f661-4ee6-a9ff-ec3ee61976e4

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_cf.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Kill_noConst_three
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_ptPow
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_comp1
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_addOf
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_ptPow
import Theorems.hex_aa.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Kill_inj3
import Theorems.hex_e5.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_addOf
import Theorems.hex_52.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Kill_inter2
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_57.hex_de.Thm_GlobalTheory_T_power_series_pow_p_frobenius
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt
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
theorem _root_.solution {p : ℕ} [Fact p.Prime] [CharP R p] (B : FB R d O) (V : Pt R 1 d) (g : PS R 2 d)
    (hV0 : ∀ i, constantCoeff (V i) = 0) (hV : B.A.act (p : O) = comp1 V (ptPow R d p 0))
    (hg : pow1 B p = ev (n := 2) ![ptPow R d p 0, pt R d 1] g) :
    ev (n := 3) ![pt R d 0, pt R d 1] g * ev (n := 3) ![pt R d 0, pt R d 2] g *
        ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] B.ph2 =
      ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] (MvPowerSeries.map (frobenius R p) B.ph2) *
        ev (n := 3) ![pt R d 0, addOf B.G.F (pt R d 1) (pt R d 2)] g := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have ns : NoConst (![ptPow R d p 0, pt R d 1, pt R d 2] : Fin 3 → Pt R 3 d) :=
    noConst_three (cc_ptPow hp 0) (cc_pt 1) (cc_pt 2)
  have s0 : ∀ i, ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (pt R d (0 : Fin 3) i) = ptPow R d p 0 i :=
    ev_pt ns 0
  have s1 : ∀ i, ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (pt R d (1 : Fin 3) i) = pt R d 1 i := ev_pt ns 1
  have s2 : ∀ i, ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (pt R d (2 : Fin 3) i) = pt R d 2 i := ev_pt ns 2
  have np : NoConst (![ptPow R d p 0, pt R d 1] : Fin 2 → Pt R 2 d) :=
    noConst_two (cc_ptPow hp 0) (cc_pt 1)
  have A : ∀ b : Pt R 3 d, (∀ l, constantCoeff (b l) = 0) →
      (∀ l, ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (b l) = b l) →
      ev (n := 3) ![pt R d 0, b] (pow1 B p) =
        ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (ev (n := 3) ![pt R d 0, b] g) := by
    intro b hb0 hb
    have n1 : NoConst (![pt R d 0, b] : Fin 2 → Pt R 3 d) := noConst_two (cc_pt 0) hb0
    rw [hg, GlobalTheory.DerivEndo.ev_ev n1 np, GlobalTheory.DerivEndo.ev_ev ns n1]
    congr 1
    funext j i
    fin_cases j
    · exact (ev_ptPow n1 0 i).trans (s0 i).symm
    · exact (ev_pt n1 1 i).trans (hb i).symm
  have cadd : ∀ i, constantCoeff (addOf B.G.F (pt R (n := 3) d 1) (pt R d 2) i) = 0 :=
    cc_addOf B.G.const (cc_pt 1) (cc_pt 2)
  have a3 : ∀ l, ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (addOf B.G.F (pt R d 1) (pt R d 2) l) =
      addOf B.G.F (pt R d 1) (pt R d 2) l := by
    intro l
    refine (ev_addOf ns (cc_pt _) (cc_pt _) l).trans ?_
    simp only [s1, s2]
  have A3 : ev (n := 3) ![comp1 (B.A.act (p : O)) (pt R d 0), pt R d 1, pt R d 2] B.ph2 =
      ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2]
        (ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] B.ph2) := by
    have n1 : NoConst (![comp1 V (pt R d 0), pt R d 1, pt R d 2] : Fin 3 → Pt R 3 d) :=
      noConst_three (cc_comp1 hV0 (cc_pt 0)) (cc_pt 1) (cc_pt 2)
    rw [GlobalTheory.DerivEndo.ev_ev ns n1, hV]
    congr 1
    funext j i
    fin_cases j
    · change ev (n := 3) ![pt R d 0] (ev (n := 1) ![ptPow R d p 0] (V i)) =
        ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] (ev (n := 3) ![pt R d 0] (V i))
      have m1 : NoConst (![pt R d 0] : Fin 1 → Pt R 3 d) := noConst_one (cc_pt 0)
      rw [GlobalTheory.DerivEndo.ev_ev m1 (noConst_one (cc_ptPow hp 0)), GlobalTheory.DerivEndo.ev_ev ns m1]
      congr 1
      funext j l
      fin_cases j
      exact (ev_ptPow m1 0 l).trans (s0 l).symm
    · exact (s1 i).symm
    · exact (s2 i).symm
  have A4 : B.ph2 ^ p = ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2]
      (ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] (MvPowerSeries.map (frobenius R p) B.ph2)) := by
    have n1 : NoConst (![pt R d 0, ptPow R d p 1, ptPow R d p 2] : Fin 3 → Pt R 3 d) :=
      noConst_three (cc_pt 0) (cc_ptPow hp 1) (cc_ptPow hp 2)
    rw [GlobalTheory.T.power_series_pow_p_frobenius R p d 3 B.ph2, GlobalTheory.DerivEndo.ev_ev ns n1]
    congr 1
    funext j i
    fin_cases j
    · exact (s0 i).symm
    · exact (ev_ptPow ns 1 i).symm
    · exact (ev_ptPow ns 2 i).symm
  apply inj3 hp
  have I := inter2 B p
  rw [A _ (cc_pt 1) s1, A _ (cc_pt 2) s2, A3, A4] at I
  have I2 : ev (n := 3) ![pt R d 0, addOf B.G.F (pt R d 1) (pt R d 2)] (pow1 B p) = _ := A _ cadd a3
  change _ = _ * ev (n := 3) ![pt R d 0, addOf B.G.F (pt R d 1) (pt R d 2)] (pow1 B p) at I
  rw [I2] at I
  rw [GlobalTheory.DerivEndo.ev_mul ns, GlobalTheory.DerivEndo.ev_mul ns, GlobalTheory.DerivEndo.ev_mul ns]
  exact I
end GlobalTheory.CompanionTheory.Ar.Kill
