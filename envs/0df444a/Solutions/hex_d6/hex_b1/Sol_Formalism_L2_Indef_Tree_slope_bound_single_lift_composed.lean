-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.slope_bound_single_lift_composed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:57:37.059191+00:00
-- url     : https://prove2.me/submissions/d99e18dc-1204-46d4-b00d-616328e99feb

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_76.hex_50.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_IndefiniteTreeX
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Theorems.hex_41.hex_f6.Thm_Formalism_L2_Indef_Tree_descent_cut_lines
import Theorems.hex_12.hex_1c.Thm_Formalism_L2_Indef_Tree_cut_lines
import Theorems.hex_45.hex_49.Thm_Formalism_L2_Indef_Tree_period_of_leaves
import Theorems.hex_72.hex_33.Thm_Formalism_L2_Indef_Tree_exp_neg_le_twelfth
import Theorems.hex_bb.hex_61.Thm_Formalism_L2_Indef_Tree_cfl_Q
import Theorems.hex_76.hex_63.Thm_Formalism_L2_Indef_Tree_g_Q
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_4e.hex_97.Thm_Formalism_ExtensionFiltration_covolume_full_assembly_weighted
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField Formalism.HN
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
attribute [instance] SlopeBoundParameters.fPl SlopeBoundParameters.dimNeZero
attribute [instance] SlopeBoundLiftData.fι SlopeBoundLiftData.nι
set_option maxHeartbeats 1000000
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc) (hC1 : 0 ≤ C1)
    (hCm : 0 ≤ Cm) (d D : ℕ) (hD : 0 < D) (hdD : d = D) (XW XWr : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ)
    (M : Submodule (𝓞 K) (Fin d → K)) (hM : Submodule.IsLattice K M) (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P)
    (hKL : LeafKL P) (hCN : LeafCN P) (hFE : LeafFE P) (hDi : LeafDiff P) (hNo : LeafNorm P)
    (hPg : PageParams P) (hFa : FacParams Cf F) (hDF : LeafDegFlat Cc F) (hEx : LeafExport Cf F)
    (hCu : LeafCut F) (hSB : LeafShareBad F) (hBR : LeafBadRows F) (hMN : LeafMuN F) (hLa : LeafLam F)
    (hRe : LeafRecord XWr M F) (hN2 : LeafNote2 Cn F) (hMe : LeafMeasure Cm (D := D) XW XWr M P)
    (hc : LeafRoot F ∧ LeafFlat Cf F ∧ LeafDeg F ∧ LeafRho F ∧ LeafShare F ∧ LeafSmall F ∧
      LeafMeans Ca Cb F ∧ LeafHS F ∧ LeafSum F ∧ CrudeSizeBound F ∧ LeafEps F ∧ LeafDescent F ∧ LeafPh F ∧
      LeafGmin F ∧ CompParams Ca Cb F) :
    Formalism.DivisionValues.lcv XW M / (D : ℝ) ≤ F.main + slopeBoundConstant Ca Cb Cf Cc C1 Cm * (P.B0 * P.llx) := by
  obtain ⟨-, -, -, hx, heps, hrd4, hv2, hv, hlrd, hLc, hlx, hllx, hx7, hcard, hm, hf, hk, hkS, hkη, hS, hR, hkR,
    hGP, hPPpp, hPPdef⟩ := hPg
  obtain ⟨hwt, hU, hw, hsh, hpq, hq0, hq1, hkap, hCLk, hδb, hn2b⟩ := hFa
  obtain ⟨-, hper⟩ := period_of_leaves P hKL hCN hFE hDi hNo hv hv2 hrd4 hLc hx
  obtain ⟨hNfg, hMkfg, hN0, hXN, hg1, hee, hsa, hint, hNM, hlogg⟩ := hCu
  obtain ⟨hδ0, hδx⟩ := hSB
  obtain ⟨hXWr, hmes⟩ := hMe
  obtain ⟨hrec, ho'⟩ := hRe
  obtain ⟨hn20, -⟩ := hN2

  have hL0 : 0 ≤ P.L := Real.rpow_nonneg (by linarith) _
  have hb1 : 1 ≤ P.b := Real.one_le_exp hL0
  have hlrd0 : 0 ≤ Real.log P.rd := Real.log_nonneg (by linarith)
  have hδ12 : F.δ ≤ 1 / 12 := le_trans hδx (exp_neg_le_twelfth _ hx7)
  have hkap0 : 0 ≤ F.kap := by linarith
  have hfN : 0 ≤ 20 * P.f * P.Nr ^ 2 * P.L := by positivity
  have hPPp0 : 0 ≤ P.PPp := by linarith
  have hQe : F.Q = 2 * (P.PPp * F.kap) + 2 * F.kap + 2 * (Real.log P.rd * F.kap) := by
    unfold SlopeBoundLiftData.Q SlopeBoundParameters.lrd; ring
  have hlk : 0 ≤ Real.log P.rd * F.kap := mul_nonneg hlrd0 hkap0
  have hPk : 0 ≤ P.PPp * F.kap := mul_nonneg hPPp0 hkap0
  have hQ2 : 2 * P.PPp * F.kap ≤ F.Q := by rw [hQe]; linarith only [hlk, hkap0]
  have hQ0 : 0 ≤ F.Q := by linarith only [hQ2, hPk]
  have hcflQ : |2 * F.cfl Cf| ≤ F.Q := by
    rw [hQe]; exact cfl_Q _ _ _ _ _ hEx (mul_nonneg hCf hL0) hCLk hlk
  have hGQ : 2 * Real.log (F.g : ℝ) ≤ F.Q := le_trans (g_Q _ _ _ _ hlogg hGP hkap hPPp0) hQ2
  have hmuNQ : |F.muN| ≤ F.Q := le_trans hMN hQ2
  have hmmQ : F.mmax ≤ F.Q := le_trans hLa hQ2
  obtain ⟨hdN, hdNs, hdb, hcut⟩ := cut_lines K (Fin F.nN → K) (Fin F.nN) (Pi.basisFun K (Fin F.nN)) F.XN hXN
    F.NN F.Mk F.e F.g hNfg hMkfg hN0 hg1 hee hsa hint hNM
  have hδQ : 12 * F.δ * F.Q = 24 * F.δ * ((P.PPp + 1 + Real.log P.rd) * F.kap) := by
    unfold SlopeBoundLiftData.Q SlopeBoundParameters.lrd; ring
  have hDF' : ∀ τ, |F.c1 τ + F.pq * P.logOm / 2| ≤ Cc * F.q' * (Real.log P.rd + |P.Lc|) := fun τ =>
    le_trans (hDF τ) (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg P.Lc]) (mul_nonneg hCc hq0))
  have hB0 : 0 ≤ P.B0 := by
    unfold SlopeBoundParameters.B0
    have : 0 ≤ P.x ^ P.eps := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ P.f * P.m * P.b := by positivity
    positivity
  have hBl : 0 ≤ P.B0 * P.llx := mul_nonneg hB0 (by linarith)
  have hBl' : P.B0 ≤ P.B0 * P.llx := by nlinarith only [hB0, hllx]
  have hdbQ : ((rkK F.bad : ℕ) : ℝ) ≤ 3 * F.δ * ((rkK F.NN : ℕ) : ℝ) := hBR
  obtain ⟨⟨hmv0, hmv⟩, hFl, hDe, hρ0, hSh, ⟨hhcs, hcc, hV⟩, ⟨hX, hmean, hTX, hTcc⟩, ⟨hA, hR1, hR2, hHSc⟩, hSu,
    -, hEps, hDs, hPh, hGm, ⟨hDY, hT20, hDT, hDρ, hcs, hBn, hδ', hbud⟩⟩ := hc
  obtain ⟨hAfg, hBfg, -, hA0, -, hXA, hXB, hinj, hmap, hht, hPh0, hmuB, hminB, hrk, hεrk, hspan⟩ := hDs
  obtain ⟨hdA, hdAB, hdesc, -, -, -, -⟩ := descent_cut_lines K (Fin F.nA → K) (Fin F.nA) (Fin F.nB → K)
    (Fin F.nB) (Fin F.nN → K) (Fin F.nN) (Pi.basisFun K (Fin F.nA)) F.XA (Pi.basisFun K (Fin F.nB)) F.XB
    (Pi.basisFun K (Fin F.nN)) F.XN hXA hXB hXN F.φ F.LA F.LB F.NN F.Mk F.e F.g (2 * F.PPh) F.abelian₂
    hAfg hBfg hNfg hMkfg hA0 hN0 hinj hmap hht hmuB hminB hrk hspan hg1 hee hsa hint hNM
  have hT0 : 0 < F.T := by linarith only [hDY, hT20]
  have hρ1 : F.ρ < 1 := by nlinarith only [hDY, hDρ, hρ0]
  have hDT0 : 0 ≤ F.DY ^ 2 / F.T := div_nonneg (sq_nonneg _) hT0.le
  have hDρ0 : 0 ≤ F.DY * F.ρ := mul_nonneg (by linarith only [hDY]) hρ0
  have hz0 : 0 ≤ F.z := by unfold SlopeBoundLiftData.z; linarith only [hDT0, hDρ0]
  have hz1 : F.z < 1 := by unfold SlopeBoundLiftData.z; linarith only [hDT, hDρ]
  have hε0 : 0 ≤ F.ε := by
    unfold SlopeBoundLiftData.ε
    have : 0 ≤ 7 * F.DY ^ 2 / F.T := div_nonneg (by positivity) hT0.le
    linarith only [this, hDρ0]
  have hεQ : F.ε * F.Q ≤ P.b / 4 := by
    have : F.ε * F.Q = 2 * (F.ε * ((P.PPp + 1 + Real.log P.rd) * F.kap)) := by
      unfold SlopeBoundLiftData.Q SlopeBoundParameters.lrd; ring
    unfold LeafEps at hEps
    rw [this]; linarith only [hEps]
  have hTX' : F.T * F.X ≤ Ca * P.LL0 * (∑ τ, F.ua τ) + F.e1 Ca := by
    have : Ca * P.LL0 * (F.U + F.E0) = Ca * P.LL0 * (∑ τ, F.ua τ) + F.e1 Ca := by
      unfold SlopeBoundLiftData.e1 SlopeBoundLiftData.U; ring
    linarith only [hTX, this]
  have hTcc' : F.T * F.cc ≤ Cb * P.LL0 * (∑ τ, F.ua τ) + F.e2 Cb := by
    have : Cb * P.LL0 * (F.U + F.E0) + F.T * F.Qcc = Cb * P.LL0 * (∑ τ, F.ua τ) + F.e2 Cb := by
      unfold SlopeBoundLiftData.e2 SlopeBoundLiftData.U; ring
    linarith only [hTcc, this]
  have hbud' : F.cs * (6 * F.DY + 10 + F.T * (F.z + 2 * F.ρ)) + (F.A * Real.log (max F.A 1) + 4) + F.R1 +
      2 * F.z * F.R2 + (F.PPf + F.mv) + F.e1 Ca + F.e2 Cb ≤ P.b / 4 := by
    linarith only [hbud, hmv, hb1]
  have hsum' : 2 * ((∑ c, F.degc c) / (∑ c, F.dc c) - (F.PPf + F.mv)) ≤ F.muU - 2 * F.mv := by
    unfold LeafSum at hSu; linarith only [hSu]
  have hGm' : 2 * F.abelian₂ ≤ F.Q := by
    unfold LeafGmin at hGm; linarith only [hGm, hQ2]
  have hPh' : F.PPh ≤ P.PPpp := hPh
  have key := Formalism.ExtensionFiltration.covolume_full_assembly_weighted K d D hD hdD XWr hXWr M hM P.Pl F.w F.w0 F.c1 F.ua F.ι F.T F.DY F.A F.cs F.X
    F.cc F.z F.ρ F.R1 F.R2 F.Bn F.δ' F.h F.sl F.δc F.dc F.degc Ca Cb (F.PPf + F.mv) (F.e1 Ca) (F.e2 Cb)
    (F.muU - 2 * F.mv) F.muA F.muN F.muG F.mmax (rkK F.LA : ℝ) (rkK F.LB : ℝ) (rkK F.NN : ℝ)
    (rkK F.good : ℝ) (rkK F.bad : ℝ) Cf Cc (F.cfl Cf) F.ε F.δ F.Q (2 * F.PPh) (2 * F.abelian₂)
    (2 * Real.log (F.g : ℝ)) (2 * (F.o' + F.n2))
    F.pq F.q' P.logOm P.x P.eps P.L P.b P.rd |P.Lc| P.llx P.LL0 P.B0 P.f P.m P.k P.S P.η P.a P.La P.R 1
    (by linarith only [hDY]) (by linarith only [hDY, hT20]) hA hcs hX hcc hz0 hz1 hρ0 hρ1 hR1 hR2 hBn hδ' hDe hSh
    hhcs hV hmean hHSc hTX' hTcc' hbud' hsum' rfl hFl
    hdA hdAB hεrk hε0 (by linarith only [hPh0]) hdesc hcflQ hGm' hεQ
    hdN hdNs hdb hdbQ hδ0 hδ12 hcut hmuNQ hmmQ hGQ hrec
    (by rw [hδQ]; linarith only [hδb, ho', hPPpp, hn2b, hb1, hPh'])
    hDF' hwt hU hw hkS hkη hcard hm hf hq0 hq1 hx heps rfl rfl (by linarith only [hrd4]) hlrd (abs_nonneg _) hLc
    hlx hllx rfl rfl hCa hCb hCf hCc hsh hS hR hkR hk hpq rfl rfl le_rfl (by rw [one_mul]; exact hper)
  have hc : 64 * (Ca + Cb + 3 * Cf) + 8 * Cc + 2 + 12 * 1 + Cm ≤ slopeBoundConstant Ca Cb Cf Cc C1 Cm := by
    unfold slopeBoundConstant; linarith only [hC1]
  have hc' := mul_le_mul_of_nonneg_right hc hBl
  have hm' : Cm * P.B0 ≤ Cm * (P.B0 * P.llx) := mul_le_mul_of_nonneg_left hBl' hCm
  show Formalism.DivisionValues.lcv XW M / (D : ℝ) ≤ (∑ σ, F.pq * F.w0 σ * P.logOm) + slopeBoundConstant Ca Cb Cf Cc C1 Cm * (P.B0 * P.llx)
  have e1 : (64 * (Ca + Cb + 3 * Cf) + 8 * Cc + 2 + 12 * 1) * P.B0 * P.llx + Cm * (P.B0 * P.llx) =
      (64 * (Ca + Cb + 3 * Cf) + 8 * Cc + 2 + 12 * 1 + Cm) * (P.B0 * P.llx) := by ring
  linarith only [key, hmes, hc', hm', e1]
end Formalism.L2.Indef.Tree
