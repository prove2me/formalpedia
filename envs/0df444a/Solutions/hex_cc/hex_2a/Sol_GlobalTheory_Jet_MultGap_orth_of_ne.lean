-- Prove2me | solution 1 for GlobalTheory.Jet.MultGap.orth_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:10:50.037711+00:00
-- url     : https://prove2.me/submissions/037ab385-846a-4afe-8677-ec91cce6a7be

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_61.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightDerivativeSumZero
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGardingKMap
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ChainBound
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneLargeGaps
import Theorems.hex_59.hex_a1.Thm_GlobalTheory_Jet_MultGap_proj_comm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Dec_FormF_rangeType
import Theorems.hex_63.hex_c6.Thm_GlobalTheory_LowHW_cdom_antisymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.MultGap
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.Jet.MultGap
theorem _root_.solution (hU : IsURepOn (Kset ε) σ) {Λ μ : Fin n → ℝ} {S T : Submodule ℂ H}
    (hS : IsKTypeOf ε σ Λ S) (hT : IsKTypeOf ε σ μ T) (hne : μ ≠ Λ) :
    ∀ x ∈ S, ∀ y ∈ T, ⟪x, y⟫_ℂ = 0 := by
  haveI := hT.1
  let Q : S →L[ℂ] H := T.starProjection.comp S.subtypeL
  by_cases hQ : Q = 0
  · intro x hx y hy
    have h1 : T.starProjection x = 0 := congrArg (fun A : S →L[ℂ] H => A ⟨x, hx⟩) hQ
    have h2 := T.starProjection_inner_eq_zero x y hy
    rwa [h1, sub_zero] at h2
  exfalso
  have hR := FormF.rangeType n ε Λ H σ S H σ Q hS (fun k hk x y hxy => by
    change T.starProjection (y : H) = σ k (T.starProjection (x : H))
    rw [hxy, proj_comm hU hT.2.1 hk]) hQ
  have hle : LinearMap.range (Q : S →ₗ[ℂ] H) ≤ T := by
    rintro _ ⟨x, rfl⟩
    exact T.starProjection_apply_mem _
  obtain ⟨v, hv, hv0, hvw⟩ := hR.2.2.2.1
  rcases hT.2.2.1 _ hle hR.2.1 with h | h
  · rw [h] at hv
    exact hv0 hv
  · obtain ⟨w, hw, hw0, hww⟩ := hT.2.2.2.1
    refine hne (GlobalTheory.LowHW.cdom_antisymm (ε := ε) (hR.2.2.2.2 μ w (h ▸ hw) hw0 hww)
      (hT.2.2.2.2 Λ v (hle hv) hv0 hvw))
end GlobalTheory.Jet.MultGap
