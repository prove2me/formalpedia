-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.embedding_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:06.968924+00:00
-- url     : https://prove2.me/submissions/674ea6b7-4dda-49fb-a880-fc20cfd63c4b

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_36.hex_28.Thm_GlobalTheory_NormLevelCompare_sq_cases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) (σ : K →+* ℂ) :
    σ δ = Complex.I * (Real.sqrt d : ℂ) ∨ σ (-δ) = Complex.I * (Real.sqrt d : ℂ) := by
  have h : σ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, hK.2.2.2.2]; simp
  rcases sq_cases h with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [map_neg, h, neg_neg])
end GlobalTheory.NormLevelCompare
