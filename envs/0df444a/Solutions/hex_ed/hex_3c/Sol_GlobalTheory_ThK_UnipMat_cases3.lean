-- Prove2me | solution 1 for GlobalTheory.ThK.UnipMat.cases3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:17:49.051703+00:00
-- url     : https://prove2.me/submissions/fd70b180-b4b6-4337-bb40-dece919d9b1c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.UnipMat
theorem _root_.solution {d₁ : ℕ} {motive : Fin (d₁ + 2) → Prop} (h0 : motive 0) (hj : ∀ j : Fin d₁, motive j.castSucc.succ)
    (hl : motive (Fin.last d₁).succ) : ∀ k, motive k := by
  intro k
  refine Fin.cases h0 (fun k => ?_) k
  exact Fin.lastCases hl hj k
end GlobalTheory.ThK.UnipMat
