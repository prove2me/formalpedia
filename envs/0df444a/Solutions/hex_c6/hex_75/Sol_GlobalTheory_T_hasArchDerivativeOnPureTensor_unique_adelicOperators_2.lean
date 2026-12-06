-- Prove2me | solution 2 for GlobalTheory.T.hasArchDerivativeOnPureTensor_unique_adelicOperators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:45:54.482482+00:00
-- url     : https://prove2.me/submissions/ea7bbf80-ed3b-47e9-a8ad-95b2ce11289c

import Mathlib
import Definitions.hex_68.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperato
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperatoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e1.hex_f4.Thm_GlobalTheory_SDUnique_sd_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {T : ℝ → ((κ → AF F) → ℂ) → (κ → AF F) → ℂ}
    {f f₁ f₂ : SInf F κ}, SD T f f₁ → SD T f f₂ → f₁ = f₂ := by
  first | exact @GlobalTheory.SDUnique.sd_unique | exact GlobalTheory.SDUnique.sd_unique | (intros; apply GlobalTheory.SDUnique.sd_unique <;> assumption)
end _root_.GlobalTheory.T
