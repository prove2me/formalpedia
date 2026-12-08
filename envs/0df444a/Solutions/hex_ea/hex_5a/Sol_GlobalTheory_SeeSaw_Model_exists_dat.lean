-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Model.exists_dat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:03:17.594924+00:00
-- url     : https://prove2.me/submissions/ac061759-7765-42d8-aec0-2b551f963c3b

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSpacesIsometricOfRankSignature
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerIsChain
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Theorems.hex_9f.hex_0a.Thm_GlobalTheory_SeeSaw_Model_isLineVec_nLine
import Theorems.hex_6e.hex_fa.Thm_GlobalTheory_SeeSaw_Model_exists_besAt
import Theorems.hex_14.hex_0b.Thm_GlobalTheory_SeeSaw_Model_nonempty_jacAt
import Theorems.hex_0c.hex_36.Thm_GlobalTheory_SeeSaw_Model_nonempty_top
import Theorems.hex_75.hex_5d.Thm_GlobalTheory_SeeSaw_Model_exists_step
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_6a.hex_1b.Thm_GlobalTheory_Models_TopExists_nonempty_top
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_1f.hex_51.Thm_GlobalTheory_SeeSaw_Inh_exists_defSp_X
import Theorems.hex_b3.hex_bf.Thm_GlobalTheory_SeeSaw_Inh_exists_kerDat
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Model
variable {D : D7}
open GlobalTheory.ChainOnto (Com PiLocalization₂)
namespace GlobalTheory.SeeSaw.Model
theorem _root_.solution (g : Geo D) (u : D.what₂.Word) (p : ∀ j, GlobalTheory.ChainOnto.Step g.c (g.st j) (g.st (j + 1)))
    (pT : ∀ j, j + 2 * 0 + 2 = D.R.m → GlobalTheory.ChainOnto.Step g.c (g.st (j + 1)) g.top.st)
    (hc : g.c.Is) (hst : ∀ j, j < D.R.m → (g.st j).Is g.c j) (htop : g.top.st.Is g.c D.R.m)
    (hp : ∀ j, j + 1 < D.R.m → (p j).Is (j + 1)) (hpT : ∀ j h, (pT j h).Is D.R.m)
    (t : ∀ j, GA D (g.st j).V) (ht : ∀ j, t j ∈ GfC (g.st j).V) (Ram : ∀ j, Submodule ℂ (Col D u j))
    (S : ∀ j, Col D u j →ₗ[ℂ] Col D u j) (rd : ∀ j, Col D u j → (D.mem u).C.Y j → GA D (D.sp.X j) → ℂ)
    (eT : (D.mem u).P.Mt → g.top.st.CC g.c) :
    ∃ d : Dat D u, d.Base ∧ d.toGeo = g ∧ d.Ram = Ram ∧ d.S = S ∧ d.rd = rd ∧ HEq d.t t ∧ HEq d.eT eT ∧
      ∀ j, j < D.R.m → (d.k j).vac ≠ 0 ∧ (d.k j).c ≠ 0 := by
  have hx : ∀ j, ∃ x : DefSp (D.sp.X j), j ≤ D.R.m → x.Is := fun j => by
    by_cases hj : j ≤ D.R.m
    · exact (Inh.exists_defSp_X D j hj).imp fun _ h _ => h
    · exact ⟨⟨0, 0, ⊥, (GlobalTheory.Unf.Inhab.nonempty_vol _).some⟩, fun h => absurd h hj⟩
  choose x hx using hx
  have hk : ∀ j, ∃ k : KerDat (D.sp.X j) (D.sp.X (j + 1)), j < D.R.m →
      k.Is g.c.ψ g.c.θ (x j) (x (j + 1)) ∧ k.vac ≠ 0 ∧ k.c ≠ 0 := fun j => by
    by_cases hj : j < D.R.m
    · obtain ⟨k, h1, h2, h3⟩ := Inh.exists_kerDat hc.std hc.inf (hx j hj.le) (hx (j + 1) hj)
      exact ⟨k, fun _ => ⟨h1, h2, h3 ▸ Finsupp.single_ne_zero.2 one_ne_zero⟩⟩
    · exact ⟨⟨1, 0, 0⟩, fun h => absurd h hj⟩
  choose k hk using hk
  have hξ := GlobalTheory.Unf.Inhab.cmHost_imaginaryGenerator_ne_zero D
  choose dB vB using fun j ρ (h : j + 2 * ρ + 2 = D.R.m) => exists_besAt h (hst j (by omega))
  let bes : ∀ j ρ, j + 2 * ρ + 2 = D.R.m → BesAt (g.st j).V (D.sp.X j) ρ := fun j ρ h =>
    ⟨_, nLine D, dB j ρ h, GlobalTheory.OrthSumExists.orthDecHsum D _ _, fun _ => D.host.xi0 ^ ρ, isLineVec_nLine (pow_ne_zero _ hξ),
      (hx j (by omega)).cpt, (vB j ρ h).some⟩
  let jac : ∀ j ρ, j + 2 * ρ + 2 = D.R.m → JacAt (g.st (j + 1)).V (D.sp.X (j + 1)) ρ := fun j ρ h =>
    (nonempty_jacAt h (hst (j + 1) (by omega))).some
  choose sBF hBF using fun j ρ (h : j + 2 * ρ + 2 = D.R.m) => exists_step (bes j ρ h).d (jac j ρ h).d ρ ρ (hp j (by omega)).weil
    ⟨_, _, (hst (j + 1) (by omega)).haar, (hst (j + 1) (by omega)).fund⟩
  choose sFB hFB using fun j σ (h : j + 2 * (σ + 1) + 2 = D.R.m) => exists_step (jac j (σ + 1) h).d
    (bes (j + 1 + 1) σ (idx_step h)).d (σ + 1) σ (hp (j + 1) (by omega)).weil
    ⟨_, _, (hst (j + 1 + 1) (by omega)).haar, (hst (j + 1 + 1) (by omega)).fund⟩
  have lnk : ∀ j σ (h : j + 2 * (σ + 1) + 2 = D.R.m), Link ((bes j (σ + 1) h).lev (x j).vol) (bes (j + 1 + 1) σ (idx_step h)).L
      (bes (j + 1 + 1) σ (idx_step h)).ζ := fun j σ h => by
    have e : D.host.xi0⁻¹ • ((bes j (σ + 1) h).lev (x j).vol).ζ = (bes (j + 1 + 1) σ (idx_step h)).ζ :=
      funext fun _ => by
        show D.host.xi0⁻¹ * D.host.xi0 ^ (σ + 1) = D.host.xi0 ^ σ
        rw [pow_succ', inv_mul_cancel_left₀ hξ]
    exact e ▸ GlobalTheory.Unf.Inhab.selfLink _
  exact ⟨{ toGeo := g, p := p, pT := pT, t := t, x := x, k := k, bes := bes, jac := jac, sBF := sBF, sFB := sFB, lnk := lnk,
           vL := fun _ _ _ => (GlobalTheory.Unf.Inhab.nonempty_volM D _ _).some, Lz := _, oT := fun n h => (nonempty_top D n h).some,
           Ram := Ram, S := S, rd := rd, eT := eT },
    ⟨hc, hst, htop, hp, hpT, ht, hx, fun j hj => (hk j hj).1, hBF, hFB⟩, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl,
    fun j hj => (hk j hj).2⟩
end GlobalTheory.SeeSaw.Model
