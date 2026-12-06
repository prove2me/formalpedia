-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.isThetaCont_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:30.55292+00:00
-- url     : https://prove2.me/submissions/e889a76a-5396-4bd8-bdda-62ecf8ca3a7a

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_24.hex_4c.Thm_GlobalTheory_ThetaAllChar_heisO_one_mul
import Theorems.hex_86.hex_9a.Thm_GlobalTheory_ThetaAllChar_isTheta_one_mul
import Theorems.hex_c7.hex_43.Thm_GlobalTheory_ThetaAllChar_words_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsExpChar ψ) {ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ} (hℓ : IsThetaCont ψ S T ℓ) {g : WO S T → ℂ}
    (hg : IsThetaFunO ψ S T g) : IsThetaCont 1 S T (ℓ ∘ₗ LinearMap.mulRight ℂ g) := by
  intro U hU
  obtain ⟨V, hV, hVg⟩ := hg.level
  have hUV : IsOpen ((U ⊓ V : AddSubgroup (WO S T)) : Set (WO S T)) := by
    rw [AddSubgroup.coe_inf]
    exact hU.inter hV
  obtain ⟨words, C, hw, hC⟩ := hℓ (U ⊓ V) hUV
  obtain ⟨Ms, C', hC', hMs, hb⟩ := words_bound hψ hg words hw
  refine ⟨Ms, C * C', hMs, ?_⟩
  intro Φ hΦ hΦU B hB hΦB
  have hlev : HasLevel ψ S T (U ⊓ V) (Φ * g) := by
    intro u hu hu0
    rw [heisO_one_mul, hΦU u (AddSubgroup.mem_inf.1 hu).1 hu0, hVg u (AddSubgroup.mem_inf.1 hu).2 hu0]
  have := hC (Φ * g) (isTheta_one_mul hΦ hg) hlev (C' * B) (mul_nonneg hC' hB) (hb Φ hΦ B hB hΦB)
  simpa [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc] using this
