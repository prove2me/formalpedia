-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.tame_fjAllFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:56:27.020309+00:00
-- url     : https://prove2.me/submissions/ebbf503f-cec9-468f-9bd9-1f92bc1c4d94

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_Unf_EvalCont_Tame_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_Unf_EvalCont_Tame_mul
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Unf_EvalCont_tame_of_bounded
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_Unf_EvalCont_continuous_psiFlag
import Theorems.hex_03.hex_75.Thm_GlobalTheory_Unf_EvalCont_tame_inner
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_03.hex_75.Thm_GlobalTheory_Grow_RapidDec_bounded
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_MixModel_HypDec_continuous_embed
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution (hd : Descent D) (hm : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedModelFormulas D) (hv : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedValues D)
    {Φ : WO B.V J.W → ℂ} (hΦ : IsThetaFunO ψ B.V J.W Φ) {φ : GA D B.A → ℂ} (hφ : IsContAut B.A φ)
    {G : GA D J.W → ℂ} (hG : RapidDec J.W G) :
    Tame fun (h : GA D J.W) (q : GA D J.W₀ × flagN J.d) =>
      fjAllFun ψ J.d B.o B.ζ s.om₀ B.vA.μ B.vA.𝓕 φ (rTrans h G) (evalBF s (s.om (1, h) Φ)) q.1 q.2 := by
  have := (GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D J.W).2.2.2.2.1
  have hψ := s.weil.std
  obtain ⟨C, hC⟩ := hG.bounded
  have hv' : Continuous fun q : GA D J.W₀ × flagN J.d => q.2.1 := continuous_subtype_val.comp continuous_snd
  refine Tame.mul (Tame.mul (tame_of_bounded ?_ fun _ _ => hC _) (tame_of_bounded (C := 1) ?_ fun _ _ => ?_))
    ((tame_inner s hd hm hv hΦ hφ).comp (u := fun q : GA D J.W₀ × flagN J.d => (q.2.1, q.1))
      (hv'.prodMk continuous_fst))
  · exact hG.continuous.comp (((hv'.comp continuous_snd).mul
      (J.d.continuous_embed.comp continuous_snd.fst)).mul continuous_fst)
  · exact ((continuous_psiFlag hψ.1.1 J.d).comp (hv'.comp continuous_snd)).star
  · rw [norm_star]; exact (hψ.1.2.1 _).le
end GlobalTheory.Unf.EvalCont
