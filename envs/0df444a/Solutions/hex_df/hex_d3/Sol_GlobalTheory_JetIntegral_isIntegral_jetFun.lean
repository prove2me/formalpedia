-- Prove2me | solution 1 for GlobalTheory.JetIntegral.isIntegral_jetFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:28.622331+00:00
-- url     : https://prove2.me/submissions/ed43b068-88e3-49e3-b0ab-3d2d47eae3af

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_92.hex_64.Thm_GlobalTheory_JetIntegral_jetFun_mem_range
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
namespace GlobalTheory.JetIntegral
theorem _root_.solution : ∀ (K'' : Type) [Field K''] [NumberField K''] (P : Out.PolAV (Sp K'')) (AA : Over (Sp (𝓞 K''))) [GrpObj AA] [IsCommMonObj AA] (φ : P.A.left ⟶ AA.left) (MM : RigLB AA) (N : ℕ) (w : LB.Iso (MM.L.pull φ) (lbPow P.L N)) (r : ℕ) (b : Fin r → (lbPow P.L N).Sec) (i₀ : (lbPow P.L N).ι) (y : epsR K'' ⟶ P.A) (Y : epsR (𝓞 K'') ⟶ AA) (c : Fin r → K'') (t : MM.L.Sec) (i : ℕ), IsModel w → ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L N).U i₀ → IsTangent Y → GlobalTheory.IsVecOver (algebraMap (𝓞 K'') K'') φ Y y → SecMaps w (secPull t φ) (secComb P.A.hom c b) → c ∈ filt (jetFun y i₀ (rigVal w i₀) b) i → IsIntegral ℤ (jetFun y i₀ (rigVal w i₀) b i c) := by
  intro K _ _ P AA _ _ φ MM N w r b i₀ y Y c t i hM hi hY hy ht hc
  have key : jetFun y i₀ (rigVal w i₀) b i c ∈ (⊥ : Subalgebra (𝓞 K) K) := by
    rw [← MaximalSpectrum.iInf_localization_eq_bot (𝓞 K) K, Algebra.mem_iInf]
    intro v
    let A := Localization.subalgebra.ofField K v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors
    haveI : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A v.asIdeal
    let x : Sp A ⟶ AA.left := spMap (algebraMap (𝓞 K) A) ≫ (show Sp (𝓞 K) ⟶ AA.left from eSec AA)
    obtain ⟨p, hp⟩ := LB.mem_of_cover MM.isLB (x (IsLocalRing.closedPoint A))
    have hp' : ⊤ ≤ x ⁻¹ᵁ MM.L.U p := fun z _ =>
      (IsLocalRing.specializes_closedPoint (R := A) z).mem_open (x ⁻¹ᵁ MM.L.U p).isOpen hp
    obtain ⟨z, hz⟩ := jetFun_mem_range hM.2.2.2.1 hM.2.2.2.2.2.2.1 hi hY hy ht hc (algebraMap (𝓞 K) A)
      A.val.toRingHom (RingHom.ext fun _ => rfl) (fun _ => p) hp'
    exact hz ▸ z.2
  obtain ⟨z, hz⟩ := Algebra.mem_bot.1 key
  exact hz ▸ z.isIntegral_coe
end GlobalTheory.JetIntegral
