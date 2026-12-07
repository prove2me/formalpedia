-- Prove2me | solution 1 for GlobalTheory.T.local_unit_indicator_integral_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:29.386823+00:00
-- url     : https://prove2.me/submissions/13fc3e3a-00cd-4668-affd-7bd7b85cd937

import Mathlib
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValue
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValueStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_05.hex_a7.Thm_GlobalTheory_UnrTate_integral_locId_eq_unrFac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E)
    (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → ∀ v : Pl F, (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → UnrAt ν w) →
    ∀ s : ℕ, 0 < s → ∀ μ : Measure (idelesAt E (evFin F v)), IsNormE E v μ →
      ∫ l : idelesAt E (evFin F v), Set.indicator {l : idelesAt E (evFin F v) | (unitFin F E v l.1 : Fv F v ⊗[F] E) ∈ GlobalTheory.SnMass.locId v 𝔞}
          (fun l => (ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ s) l ∂μ = unrFac ν 𝔞 (s : ℂ) v := by
  first | exact @GlobalTheory.UnrTate.integral_locId_eq_unrFac | exact GlobalTheory.UnrTate.integral_locId_eq_unrFac | (intros; apply GlobalTheory.UnrTate.integral_locId_eq_unrFac <;> assumption)
end _root_.GlobalTheory.T
