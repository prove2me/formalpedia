-- Prove2me | solution 1 for GlobalTheory.FockBottom.low_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:10:51.379935+00:00
-- url     : https://prove2.me/submissions/bf080078-4118-4cf3-9bd9-2226c70326fb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_ad.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameExistsStatement
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirstStatement
import Definitions.hex_f6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineSecondStatement
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineThirdStatement
import Definitions.hex_80.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSupStatement
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_68.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleDenseStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImageStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeLeFixedDegreeStatement
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorCharacterStatement
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzeroStatement
import Definitions.hex_3d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpanStatement
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Theorems.hex_9a.hex_fb.Thm_GlobalTheory_FockBottom_q_genOp
import Theorems.hex_03.hex_e2.Thm_GlobalTheory_FockBottom_range_eq
import Theorems.hex_6b.hex_0e.Thm_GlobalTheory_FockBottom_actsBy_second
import Theorems.hex_da.hex_70.Thm_GlobalTheory_FockBottom_admissible_weil_action
import Theorems.hex_c6.hex_f3.Thm_GlobalTheory_FockBottom_surj_q
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_FockBottom_keeps_q
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_d9.hex_95.Thm_GlobalTheory_FockBottom_acts_unique
import Theorems.hex_d7.hex_2c.Thm_GlobalTheory_FockBottom_exp_of_kInf
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_FockBottom_isExp_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_1f.hex_18.Thm_GlobalTheory_RealLift_Main_pol_eq
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_35.hex_1d.Thm_GlobalTheory_T_lowPart_invariant_submodule_dense
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge
open GlobalTheory GlobalTheory.FockBottom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {a a' P Q R S : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {Rm : RealMaps F a a'}
  {Rf : FinMaps F a a'} {A : InfinitePlace F → Matrix (Fin a) (Ix P Q) ℂ}
  {C : InfinitePlace F → Matrix (Fin (a + a')) (Ix R S) ℂ} {Φ : Tens F P Q R S →ₗ[ℂ] SInf F (Fin a × Fin (a + a'))}
namespace GlobalTheory.FockBottom
theorem _root_.solution (hKP : KP) (hM : IsMatched B G X om om' Rm Rf) (hD : IsFockData B G.M A C Φ) (N : Submodule ℂ Rm.Pi)
    (hle : N ≤ lowPartInf B G.M Rm.p) (hN : ∀ w Z, IsKC Z → ∀ v ∈ N, fockOp (Rm.p ∘ₗ Φ) w Z v ∈ N) :
    N = ⊥ ∨ N = lowPartInf B G.M Rm.p := by
  refine GlobalTheory.T.lowPart_invariant_submodule_dense hKP F E σ B a a' G X om om' Rm Rf hM N hle fun k hk f hf f₁ hf₁ hfN => ?_
  obtain ⟨T, rfl⟩ := Main.pol_eq B G.M Φ (range_eq hM.triple hD) hf
  obtain ⟨Yg, U, hKC, hU, hA⟩ := exp_of_kInf hM.triple.base.cm hD.1.1.2.2 hD.1.2.2 (actsBy_second hKP hM.triple hD)
    (admissible_weil_action hM.triple) hk
  rw [acts_unique hf₁ (hA T)]
  refine isExp_mem hU (N.comap (Rm.p ∘ₗ Φ)) (fun v hv => ?_) hfN
  rw [Submodule.mem_comap, q_genOp (surj_q hM hD) (keeps_q hKP hM hD), LinearMap.sum_apply]
  exact N.sum_mem fun w _ => N.add_mem (hN w _ (hKC w) _ hv) (N.smul_mem _ hv)
end GlobalTheory.FockBottom
