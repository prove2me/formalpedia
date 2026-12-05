-- Prove2me | solution 1 for PositivityTheory.ThKEst.CS.dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:02.255584+00:00
-- url     : https://prove2.me/submissions/2e9a2b73-1473-4005-a0a3-a65631bb8ebc

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumA
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_d6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSubgroupCountableAndExistsStrictFundamen
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_35.hex_4f.Thm_PositivityTheory_ThKEst_CS_dot_single
import Theorems.hex_a5.hex_f1.Thm_PositivityTheory_ThKEst_CS_ratH_apply
import Theorems.hex_9c.hex_c6.Thm_PositivityTheory_ThKEst_CS_ratH_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.CS
variable (F : Type) [Field F] [NumberField F] (κ : Type)
variable {F κ}
variable [Fintype κ]
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) (hann : RatOfKer ψ) :
    Dual (ratH F κ) fun ξ u => ψ (u ⬝ᵥ ratH F κ ξ) := by
  exact {
    inj := by
      have : Nontrivial (AF F) := by
        show Nontrivial (AdeleRing (𝓞 F) F)
        unfold AdeleRing
        infer_instance
      intro ξ η h
      funext l
      exact (algebraMap F (AF F)).injective (congrFun h l)
    cont ξ := by
      have h : Continuous fun u : κ → AF F => u ⬝ᵥ ratH F κ ξ :=
        continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
      exact hψ.1.comp h
    norm ξ u := hψ.2.1 _
    addl ξ η u := by rw [map_add, dotProduct_add, AddChar.map_add_eq_mul]
    addr ξ u v := by rw [add_dotProduct, AddChar.map_add_eq_mul]
    triv ξ η := by rw [ratH_dot, hψ.2.2.1]
    sep u hu := by
      classical
      have key : ∀ i, ∃ c : F, algebraMap F (AF F) c = u i := fun i => hann (a := u i) (by
        rintro _ ⟨a, rfl⟩
        rw [mul_comm, ← dot_single]
        exact hu _)
      choose c hc using key
      exact ⟨c, funext hc⟩
    nondeg ξ hξ := by
      classical
      obtain ⟨x, hx⟩ := hψ.2.2.2
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hξ
      refine ⟨Pi.single l (x * algebraMap F (AF F) (ξ l)⁻¹), ?_⟩
      rwa [single_dotProduct, ratH_apply, mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, mul_one]
    cpt := by
      obtain ⟨K, hK, hKc⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
      refine ⟨Set.univ.pi fun _ => K, isCompact_univ_pi fun _ => hK, fun u => ?_⟩
      choose ξ hξ using fun l => hKc (u l)
      exact ⟨ξ, fun l _ => hξ l⟩ }
