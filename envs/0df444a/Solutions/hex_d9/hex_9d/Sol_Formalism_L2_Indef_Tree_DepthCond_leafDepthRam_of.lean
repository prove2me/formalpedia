-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthCond.leafDepthRam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:55:06.780884+00:00
-- url     : https://prove2.me/submissions/f9447afd-c2dc-490a-bb83-977e436d55ad

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_05.hex_44.Thm_Formalism_EigenvalueLevelCeiling_plc_conjPl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
open Module NumberField IsDedekindDomain
namespace Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
section Record
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
private lemma two_mem_small_nd (Nd : NumDatum) : 2 ∈ Nd.H.small := by
  show 2 ∈ Nd.H.QS.primeFactors
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_trans (dvd_pow_self 2 (by omega)) Nd.H.tower_dvd, Nd.H.QS_pos.ne'⟩
private lemma ram_at (O : OnObj S P c) (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ)
    (ν νW sW s1 : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (cR : RoundCore) (cM : RamCore)
    (v : HeightOneSpectrum (𝓞 K)) (j : Bs.J) (l D D' C₀ : ℝ)
    (he1 : 1 ≤ e₁ v) (he2 : 1 ≤ e₂ v) (hram : ramw v = (e₁ v : ℤ) * (e₂ v : ℤ))
    (hE : (O.E v j : ℤ) ≤ (e₁ v : ℤ) * ⌈(e₂ v : ℝ) * O.T * (ν v j + 1)⌉)
    (hS : ν v j = νW v j + sW v j) (hσ : (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.T * sW v j + s1 v j)
    (hl : 1 < l) (hT0 : 0 ≤ O.T) (hν : νW v j ≤ D / (l - 1)) (hs1 : 0 ≤ s1 v j) (hD : O.T * D ≤ D')
    (hW : D' ≤ C₀ * O.k * O.sB j) (hP : C₀ * O.k ≤ l - 1) (hB : 0 ≤ O.sB j) :
    O.e0 v j ≤ O.sB j + O.T + 1 := by
  have hr : ((ramw v : ℤ) : ℝ) = (e₁ v : ℝ) * (e₂ v : ℝ) := by rw [hram]; push_cast; ring
  have hround := cR (e₁ v) (e₂ v) (O.T * (ν v j + 1)) (O.E v j) he1 he2 (by rw [← mul_assoc]; exact hE)
  have he2' : (1 : ℝ) ≤ e₂ v := by exact_mod_cast he2
  have hinv : 1 / (e₂ v : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact he2'
  have hX : (O.E v j : ℝ) / ((e₁ v : ℝ) * (e₂ v : ℝ)) < O.T * (νW v j + sW v j + 1) + 1 := by
    rw [← hS]; linarith
  have hm := cM l O.T (νW v j) (sW v j) (s1 v j) D D' C₀ O.k (O.sB j) _ hl hT0 hν hs1 hD hW hP hB hX
  have he0 : O.e0 v j = (O.E v j : ℝ) / ((e₁ v : ℝ) * (e₂ v : ℝ)) - (O.T * sW v j + s1 v j) := by
    rw [← hσ, ← hr]
    simp only [OnObj.e0, sub_div]
  rw [he0]
  exact hm
end Record
end Formalism.L2.Indef.Tree.DepthCond
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
namespace Formalism.L2.Indef.Tree.DepthCond
theorem _root_.solution (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ)
    (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ) (ν νW sW s1 : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL Dk : Bs.J → ℝ) (C₀ : ℝ)
    (cR : RoundCore) (cM : RamCore) (cF : FjPCore) (cD : FRamDCore)
    (hPg : LeafPage O) (hSz : LeafSizes O) (tE : TieE O e₁ e₂ ν) (tF : ContentEqualsDatumContent N Nd ι)
    (tP : TiePrimes O Nd) (tK : TieFK O Nd)
    (tS : TieScale S ν νW sW) (tσ : TieSigma O sW s1) (iν : CrudeRam O νW DL) (iS : SprimeRam O s1) (iD : DegScale O DL Dk) (iW : DegWeight O Dk C₀) (iP : PageRam O C₀) (iB : WtRam O Nd ι) :
    LeafDepthRam N O := by
  obtain ⟨hC, hk, hm, hf, hT0, hSc, heta, hbp, hvd, hNc, hg1p, hg2p, hq1p, hddp, hg12, hqd, hqg1, hqg2,
    hdg1, hdg2, hg1s, hg2s, hq1s, hdds, hx⟩ := hPg
  obtain ⟨tg1, tg2, tq, td, tsm⟩ := tP
  have h2s : 2 ∈ O.sm := by rw [tsm]; exact two_mem_small_nd Nd
  obtain ⟨tf, tk⟩ := tK
  obtain ⟨hwt, -⟩ := hSz
  intro w hw hpl j
  have hbad : plc w ∈ O.Bad := by
    unfold OnObj.Bad
    rcases hpl with h | h <;> simp [h]
  have hl1 : (1 : ℝ) < (plc w : ℝ) := by
    have hpr : (plc w).Prime := by rcases hpl with h | h <;> rw [h] <;> assumption
    exact_mod_cast hpr.one_lt
  have hB : 0 ≤ O.sB j := by
    unfold OnObj.sB OnObj.Se
    exact add_nonneg (hwt j).1 (mul_nonneg (by linarith) (add_nonneg hSc heta))
  have hPl : C₀ * O.k ≤ (plc w : ℝ) - 1 := by
    rcases hpl with h | h <;> rw [h]
    exacts [iP.1, iP.2]
  have key : ∀ v, plc v = plc w → νW v j ≤ DL j / ((plc w : ℝ) - 1) → 0 ≤ s1 v j →
      ν v j = νW v j + sW v j →
      (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.T * sW v j + s1 v j →
      (1 ≤ e₁ v ∧ 1 ≤ e₂ v ∧ ramw v = (e₁ v : ℤ) * (e₂ v : ℤ) ∧ ∀ j, (O.E v j : ℤ) ≤
        (e₁ v : ℤ) * ⌈(e₂ v : ℝ) * O.T * (ν v j + if plc v ∈ O.Bad then 1 else 0)⌉) →
      O.e0 v j ≤ O.sB j + O.T + 1 := by
    intro v hv hν hs1 hS hσ hq
    obtain ⟨he1, he2, hram, hE⟩ := hq
    have hE' := hE j
    rw [if_pos (by rw [hv]; exact hbad)] at hE'
    exact ram_at O e₁ e₂ ν νW sW s1 cR cM v j (plc w) (DL j) (Dk j) C₀ he1 he2 hram hE' hS hσ hl1 hT0
      hν hs1 (iD j) (iW j) hPl hB
  have hν := iν w hw hpl j
  have hs := iS w hw hpl j
  have htE := tE w hw
  have htS := tS w hw
  have htσ := tσ w hw
  refine ⟨key w rfl hν.1 hs.1 (htS.1 j) (htσ.1 j) htE.1,
    key (conjPl w) (plc_conjPl w) hν.2 hs.2 (htS.2 j) (htσ.2 j) htE.2, ?_, ?_⟩
  · intro hq
    rw [tF w j]
    show Nd.FjP (ι j) (plc w) = 0
    refine (cF Nd (ι j) (plc w)).2.1 ?_ ?_ (Or.inr ?_)
    · rw [hq, ← tg1]; exact hqg1
    · rw [hq, ← tg2]; exact hqg2
    · rw [hq, tq]
  · intro hd
    rw [tF w j]
    show -(2 * (O.f * O.k * O.bp)) ≤ Nd.FjP (ι j) (plc w) ∧ Nd.FjP (ι j) (plc w) ≤ 0
    have hdne2 : O.dd ≠ 2 := fun h => hdds (by rw [h]; exact h2s)
    have hF : Nd.FjP (ι j) (plc w) = Nd.FRamD (ι j) :=
      (cF Nd (ι j) (plc w)).2.2 (by rw [hd, ← tg1]; exact hdg1) (by rw [hd, ← tg2]; exact hdg2)
        (by rw [hd]; exact hdne2) (by rw [hd, ← tq]; exact fun h => hqd h.symm) (by rw [hd, td])
    have hk1 : 1 ≤ Nd.R.k := by
      have h1 : (1 : ℝ) ≤ (Nd.R.k : ℝ) := by rw [← tk]; exact hk
      exact_mod_cast h1
    obtain ⟨h1, h2⟩ := cD Nd (ι j) O.bp hk1 (iB j)
    rw [hF]
    refine ⟨le_trans ?_ h1, h2⟩
    rw [tf, tk]
    have hn : (0 : ℝ) ≤ Nd.R.n := Nat.cast_nonneg _
    have hk' : (1 : ℝ) ≤ Nd.R.k := by exact_mod_cast hk1
    nlinarith [mul_nonneg (mul_nonneg hn hbp) (by linarith : (0 : ℝ) ≤ 3 * (Nd.R.k : ℝ) + 1)]
end Formalism.L2.Indef.Tree.DepthCond
