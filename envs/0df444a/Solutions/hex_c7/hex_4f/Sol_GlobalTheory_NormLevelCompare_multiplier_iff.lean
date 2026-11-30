-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.multiplier_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:14.755749+00:00
-- url     : https://prove2.me/submissions/2e5ebf70-722f-46c0-a246-9b344ce3a7e9

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_f0.hex_8c.Thm_GlobalTheory_NormLevelCompare_tr_bilinForm
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_NormLevelCompare_ue_val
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
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
omit [Module E W] [IsScalarTower ℚ E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (ψ : LinearMap.BilinForm ℚ W)
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) (ν : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Afˣ) :
    IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier ψ (cj e W g) (ue e ν) ↔ IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasMultiplier ψ g ν := by
  unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasMultiplier
  rw [(tr e W).surjective.forall₂]
  refine forall₂_congr fun x y => ?_
  rw [cj_tr, cj_tr, tr_bilinForm, tr_bilinForm, ue_val, ← map_mul]
  exact e.injective.eq_iff
end GlobalTheory.NormLevelCompare
