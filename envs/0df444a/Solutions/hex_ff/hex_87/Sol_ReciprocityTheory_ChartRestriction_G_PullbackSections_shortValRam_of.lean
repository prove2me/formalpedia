-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.shortValRam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:38:05.972526+00:00
-- url     : https://prove2.me/submissions/04c525f5-4066-4c54-af62-28e1dd6164d0

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Theorems.hex_fd.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_le_nval_comb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_DF_wtA_le
import Theorems.hex_af.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_differentExponent_nonneg
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hV : ShortValChartSt) (hCR : ChartValueRamifiedAnyLevel) (D : D7) (T : Full D) (hF : LawsFull T)
    (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (g : T.toTop.R j) (Λ : GenLat D.host.E w.n) (N : ℕ)
    (x0 : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F)
    (hsec : g ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n) (hU : Λ.Unimod) (hTb : Λ.TrivAt (badN D))
    (hTl : Λ.TrivAt (T.dδ j w.n).l₂.M) (hLev : Λ.LevOK N (T.dδ j w.n).l₂.M)
    (hAdm : AdmX (l := T.Q.l) (decide (w.n = D.R.nV)) x0) (hP : P ∈ harmL T.Q.c Λ (wtA w))
    (hR : IsShortRule (T.Q.Xo j) T.Q.c (T.dδ j w.n) Λ N x0 P g)
    (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (ho : OverLa la Tc.V io e) (hy : yI.IsAlg) (p : ℕ)
    (hp : p ∈ ({2, D.host.q, D.host.d} : Finset ℕ)) (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal)
    (hN : (N : 𝓞 T.Q.c.F) ∉ la.asIdeal) (hA : AdaptAt Λ la) :
    (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * vdP D p * (Formalism.MainNotions.WeightAlgebra.DF w : ℝ) / 2)) : ℝ) : EReal) ≤
      nval Tc.V e (evI yI g) := by
  have hv : (0 : ℤ) ≤ vLa la ((p : ℕ) : T.Q.c.F) := by
    clear hV hCR hsec hU hTb hTl hLev hAdm hP hR ho hy hp hpl hN hA
    unfold vLa
    have hle : la.valuation T.Q.c.F ((p : ℕ) : T.Q.c.F) ≤ 1 := by
      simpa using la.valuation_le_one (K := T.Q.c.F) ((p : ℕ) : 𝓞 T.Q.c.F)
    by_cases h0 : la.valuation T.Q.c.F ((p : ℕ) : T.Q.c.F) = 0
    · rw [h0, WithZero.log_zero]; simp
    · have h1 := (WithZero.log_le_log h0 one_ne_zero).2 hle
      rw [WithZero.log_one] at h1
      omega
  letI : StarRing (𝓞 D.host.E) :=
    { star := T.Q.H.bar
      star_involutive := fun a => by
        apply NumberField.RingOfIntegers.ext
        rw [T.Q.H.bar_eq, T.Q.H.bar_eq]
        first
        | simp
        | exact IsCMField.complexConj_apply_apply _ _
      star_mul := fun a b => by rw [map_mul, mul_comm]
      star_add := fun a b => map_add _ a b }
  have hs : ∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a := fun a => rfl
  obtain ⟨T', iT, e', ho', yI', -, io₂, hio₂, yI₂, hy₂, -, C, ι, hι, cf, P', gm, k, hP', hgm, hcf, hle⟩ :=
    hV D T hF j hj hs w g Λ N x0 P hsec hU hTb hTl hLev hAdm hP hR Tc io yI e la ho hy hN hA
  refine le_trans ?_ hle
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_nval_comb e' cf _ _ hcf (fun i => hCR D T.toTop hF.p j hj hs _ _ _
    T' (iT.comp io) io₂ hio₂ yI₂ e' la ho' hy₂ p hp hpl C k (wtA w) w.n P' hP' (gm i) (hgm i)))
  have h1 := DF_wtA_le T.toTop j w
  have h2 := differentExponent_nonneg D p
  have h3 : (0 : ℝ) ≤ ((vLa la ((p : ℕ) : T.Q.c.F) : ℤ) : ℝ) := by exact_mod_cast hv
  have h4 : (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) ≤ (WeightAlgebra.DF w : ℝ) := by exact_mod_cast h1
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h3 h2)
  linarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections
