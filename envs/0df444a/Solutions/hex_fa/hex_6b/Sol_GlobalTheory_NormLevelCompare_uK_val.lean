-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.uK_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:48:07.549209+00:00
-- url     : https://prove2.me/submissions/6054d675-5558-4a78-9005-5ebd25b1d727

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_05.hex_6a.Thm_GlobalTheory_NormLevelCompare_trAlg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (s : (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ) :
    (uK e K s : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af ⊗[ℚ] K) = tr e K s := trAlg_eq e K _
end GlobalTheory.NormLevelCompare
