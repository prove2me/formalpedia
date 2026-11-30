-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GoodChartDim_proof_c39224e52d11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:23:03.937456+00:00
-- url     : https://prove2.me/submissions/caa1bfaf-e023-47fc-9a4a-8527d811dbc2

import Mathlib
import Definitions.hex_8a.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StGoodChartDim
import Definitions.hex_e1.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StConeVanishingHomog
import Definitions.hex_ff.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StConeSliceIdeal
import Definitions.hex_aa.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDehomogPrime
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_aa.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartZeroSet
import Definitions.hex_64.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartHomogenise
import Definitions.hex_c8.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartDehomog
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_4b.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartDim
import Theorems.hex_ab.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_segreCone_smul_97061b6be25b
import Theorems.hex_93.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_projChartSet_eq_608aea2db78c
import Theorems.hex_e1.hex_91.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_linForm_single__ee52f128aff3
import Theorems.hex_72.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_segreChartSet_eq_6edfe04a2f43
import Theorems.hex_c2.hex_33.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_linForm_sub_one_not_mem_3340afce65b2
import Theorems.hex_1d.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_exists_X_not_mem_0408fa2d2dd6
import Theorems.hex_94.hex_79.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_le_of_homog_le_sup_94e75daff410
import Theorems.hex_2c.hex_08.Thm_P2M_GroundTheory_Heights__Heights_GoodChartDim_eq_of_add_one_eq_14f6327c48eb
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_08.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ChartHomogenise_proof_a08065262b6f
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_Heights__Heights_GoodChartZeroSet_proof_337a19539709
import Theorems.hex_65.hex_af.Thm_P2M_GroundTheory_Heights__Heights_SegreChartDim_proof_4e503d72b794
import Theorems.hex_f9.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SegreChartZeroSet_proof_17ca30ede7f1
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_13.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_dimPIT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar mcPts segre)
open GoodChartDim
namespace GroundTheory.Heights₂.Heights
namespace GoodChartDim
theorem _root_.solution (h₁ : ConeVanishingHomog.Statement) (h₂ : ConeSliceIdeal.Statement)
    (h₃ : ChartDehomogPrime.Statement) : GoodChartDim.Statement := by
  classical
  intro K _ ι _ P e m σ Ψ hP J hJ
  have hC := segreCone_smul hP σ
  set t := psiCoeffs σ Ψ
  have hS : projChartSet P σ Ψ = {x | x ∈ segreCone P σ ∧ eval x (linForm t) = 1} := projChartSet_eq P σ Ψ
  have hJp : J.IsPrime := hJ.1.1
  have hIJ : projChartIdeal P σ Ψ ≤ J := hJ.1.2
  set H := vanishingIdeal ℂ (segreCone P σ)
  have hH : IsHomogIdeal H := h₁ m _ hC
  have hHI : H ≤ projChartIdeal P σ Ψ := by
    rw [projChartIdeal, hS]; exact vanishingIdeal_anti_mono fun x hx => hx.1
  have hℓ1 : linForm t - 1 ∈ projChartIdeal P σ Ψ := by
    rw [projChartIdeal, hS, mem_vanishingIdeal_iff]
    intro x hx
    simp [hx.2]

  obtain ⟨W, hW, hℓW, hWJ, hWcore⟩ := ChartHomogenise.proof ℂ m J t hJp (hIJ hℓ1)
  have hHW : H ≤ W := hWcore H hH (hHI.trans hIJ)
  obtain ⟨a, ha⟩ := exists_X_not_mem hℓW
  set u : Fin m → ℂ := Pi.single a 1
  have huW : linForm u ∉ W := by rw [linForm_single']; exact ha
  have hT : segreChartSet P σ (σ a) = {x | x ∈ segreCone P σ ∧ eval x (linForm u) = 1} :=
    segreChartSet_eq P σ a

  have := h₃ ℂ m W u hW huW
  have hTJ' : segreChartIdeal P σ (σ a) ≤ W ⊔ Ideal.span {linForm u - 1} := by
    rw [segreChartIdeal, hT]; exact h₂ m _ u W hC hHW
  obtain ⟨Q₀, hQ₀, hQ₀J'⟩ := Ideal.exists_minimalPrimes_le hTJ'
  have hdimQ₀ := SegreChartDim.proof K ι P e m σ (σ a) hP Q₀ (mem_segreChartComponents.2 hQ₀)
  have hu1 : linForm u - 1 ∈ segreChartIdeal P σ (σ a) := by
    rw [segreChartIdeal, hT, mem_vanishingIdeal_iff]
    intro x hx
    simp [hx.2]
  have hHT : H ≤ segreChartIdeal P σ (σ a) := by
    rw [segreChartIdeal, hT]; exact vanishingIdeal_anti_mono fun x hx => hx.1
  obtain ⟨V, hV, huV, hVQ₀, hVcore⟩ := ChartHomogenise.proof ℂ m Q₀ u hQ₀.1.1 (hQ₀.1.2 hu1)
  have hHV : H ≤ V := hVcore H hH (hHT.trans hQ₀.1.2)
  have hVW : V ≤ W := le_of_homog_le_sup hV.isHomog hW.isPrime hW.isHomog huW
    ((le_sup_left.trans hVQ₀.le).trans hQ₀J')

  have hIV : projChartIdeal P σ Ψ ≤ V ⊔ Ideal.span {linForm t - 1} := by
    rw [projChartIdeal, hS]; exact h₂ m _ t V hC hHV
  have hVJ : V ⊔ Ideal.span {linForm t - 1} ≤ J :=
    sup_le (hVW.trans (le_sup_left.trans hWJ.le)) ((Ideal.span_singleton_le_iff_mem _).2 (hIJ hℓ1))
  have hJmin : J ∈ (V ⊔ Ideal.span {linForm t - 1}).minimalPrimes :=
    ⟨⟨hJp, hVJ⟩, fun Z hZ hZJ => hJ.2 ⟨hZ.1, hIV.trans hZ.2⟩ hZJ⟩
  have hQ₀min : Q₀ ∈ (V ⊔ Ideal.span {linForm u - 1}).minimalPrimes := by
    have := hQ₀.1.1
    rw [hVQ₀, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl

  have d₁ := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.dimPIT ℂ (Fin m) V J (linForm t - 1) hV.isPrime
    (linForm_sub_one_not_mem hV.isHomog hV.isPrime.ne_top t) hJmin
  have d₂ := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.dimPIT ℂ (Fin m) V Q₀ (linForm u - 1) hV.isPrime
    (linForm_sub_one_not_mem hV.isHomog hV.isPrime.ne_top u) hQ₀min
  rw [← d₂, hdimQ₀] at d₁
  exact eq_of_add_one_eq d₁
end GoodChartDim
end GroundTheory.Heights₂.Heights
