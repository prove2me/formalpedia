-- Prove2me | solution 2 for GlobalTheory.SWQ.FinAnnih.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T17:46:59.080277+00:00
-- url     : https://prove2.me/submissions/d0559076-89cd-4517-82b0-aeb897da6e50

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_d7.hex_dd.Thm_GlobalTheory_SWQ_FinAnnih_norm_le_one_iff
import Theorems.hex_67.hex_0f.Thm_GlobalTheory_SWQ_FinAnnih_natCast_mul_apply
import Theorems.hex_e4.hex_01.Thm_GlobalTheory_SWQ_FinAnnih_mem_intAd_iff
import Theorems.hex_26.hex_1a.Thm_GlobalTheory_SWQ_FinAnnih_local_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_68.hex_32.Thm_GlobalTheory_AdelicFactorial_tendsto_factorial_adicCompletion
import Theorems.hex_89.hex_08.Thm_GlobalTheory_GaugeEx_CharLoc_char_local
import Theorems.hex_66.hex_0d.Thm_GlobalTheory_LocalNormBound_local_bound
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution (ψ : AddChar (AF F) ℂ) [IsTotallyReal F] (hψ : IsCharAF F ψ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : Af F, (∀ v, ∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (evalV F v x * t) = 1) →
      (d : Af F) * x ∈ Formalism.UG.intAd F := by
  obtain ⟨h1, h2, -⟩ := GlobalTheory.GaugeEx.CharLoc.char_local F ψ hψ
  have hS := Filter.eventually_cofinite.1 h2
  set S := {v : HeightOneSpectrum (𝓞 F) | ¬ ∀ y : Fv F v,
    (∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (y * t) = 1) ↔ y ∈ v.adicCompletionIntegers F} with hSdef
  choose R hR using fun v => local_bound ψ v (h1 v)
  have hev : ∀ v ∈ S, ∀ᶠ k : ℕ in atTop, ‖((k.factorial : ℕ) : Fv F v)‖ * R v < 1 := by
    intro v _
    have ht := ((GlobalTheory.AdelicFactorial.tendsto_factorial_adicCompletion F v).norm).mul_const (R v)
    rw [norm_zero, zero_mul] at ht
    exact ht.eventually_lt_const one_pos
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite hS).2 hev).exists
  refine ⟨k.factorial, k.factorial_pos, fun x hx => ?_⟩
  rw [mem_intAd_iff]
  intro v
  rw [natCast_mul_apply]
  by_cases hv : v ∈ S
  · rw [← norm_le_one_iff, norm_mul]
    have hb := hR v _ (hx v)
    calc ‖((k.factorial : ℕ) : Fv F v)‖ * ‖evalV F v x‖ ≤ ‖((k.factorial : ℕ) : Fv F v)‖ * R v :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ 1 := (hk v hv).le
  · have hv' : ∀ y : Fv F v,
        (∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (y * t) = 1) ↔ y ∈ v.adicCompletionIntegers F := by
      by_contra hc
      exact hv hc
    exact mul_mem (natCast_mem _ _) ((hv' _).1 (hx v))
end GlobalTheory.SWQ.FinAnnih
