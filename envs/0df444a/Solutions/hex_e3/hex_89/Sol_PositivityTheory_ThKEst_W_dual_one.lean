-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.dual_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:37:51.008806+00:00
-- url     : https://prove2.me/submissions/17c9a1b2-ea03-4485-8b20-5784476f7fba

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_89.hex_08.Thm_GlobalTheory_GaugeEx_CharLoc_char_local
import Theorems.hex_63.hex_f5.Thm_PositivityTheory_ThKEst_W_isCompact_box
import Theorems.hex_2f.hex_d8.Thm_PositivityTheory_ThKEst_W_mul_fi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution [IsTotallyReal F] {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) : ∃ C : Set (Af F), IsCompact C ∧
    ∀ y, (∀ a : Af F, (∀ v, a v ∈ v.adicCompletionIntegers F) → ψ (fi F (a * y)) = 1) → y ∈ C := by
  obtain ⟨h1, h2, -⟩ := GlobalTheory.GaugeEx.CharLoc.char_local F ψ hψ
  choose b hb using h1
  have hO : ∀ v : Pl F, IsCompact (v.adicCompletionIntegers F : Set (Fv F v)) := fun v => isCompact_iff_compactSpace.2
    (GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v)
  let P : Pl F → Prop := fun v => ∀ y : Fv F v,
    (∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (y * t) = 1) ↔ y ∈ v.adicCompletionIntegers F
  refine ⟨_, isCompact_box (fun v => if P v then (v.adicCompletionIntegers F : Set (Fv F v)) else
    (b v * ·) '' (v.adicCompletionIntegers F : Set (Fv F v))) (fun v => ?_) ?_, fun y hy v => ?_⟩
  · split_ifs
    · exact hO v
    · exact (hO v).image (continuous_const.mul continuous_id)
  · filter_upwards [h2] with v hv
    rw [if_pos hv]
  · have key : ∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (evalV F v y * t) = 1 := fun t ht => by
      have := hy (singleFin v t) fun u => by
        show evalV F u (singleFin v t) ∈ _
        by_cases e : u = v
        · subst e; rwa [evalV_singleFin_self]
        · rw [evalV_singleFin_ne e]; exact zero_mem _
      rw [show fi F (singleFin v t * y) = atPlace v t * fi F y from (mul_fi (atPlace v t) y).symm, atPlace_mul_right,
        mul_comm] at this
      exact this
    split_ifs with h
    · exact (h _).1 key
    · have hb0 : b v ≠ 0 := fun h0 => hb v (by simpa [h0] using key 0 (zero_mem _))
      refine ⟨evalV F v y / b v, ?_, mul_div_cancel₀ _ hb0⟩
      by_contra hn
      have h3 := ((v.adicCompletionIntegers F).mem_or_inv_mem _).resolve_left hn
      have hy0 : evalV F v y ≠ 0 := fun h0 => hn (by rw [h0, zero_div]; exact zero_mem _)
      have := key _ h3
      rw [inv_div, mul_div_cancel₀ _ hy0] at this
      exact hb v this
