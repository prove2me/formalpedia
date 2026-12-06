-- Prove2me | solution 1 for GlobalTheory.ThKUTrCont.natCast_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:18:05.870534+00:00
-- url     : https://prove2.me/submissions/c2ab703f-1f6c-484b-863c-cf314426dbcd

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.S
namespace GlobalTheory.ThKUTrCont
theorem _root_.solution {N : ℕ} (K : ℕ) {x : E ⊗[F] Formalism.MainNotions.S.Af F} (h : (N : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E) :
    ((K * N : ℕ) : E ⊗[F] Formalism.MainNotions.S.Af F) * x ∈ IntAf F E := by
  rw [Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ K) h
end GlobalTheory.ThKUTrCont
