-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:28.687478+00:00
-- url     : https://prove2.me/submissions/ec8326bb-1518-4119-b3c9-8c4799d4c7bd

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_contrL_apply
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_adjL_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply


attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
namespace GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
theorem _root_.solution {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (F : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) :
    dbarAdjF G ψ F z = ∑ a, adjL G a (d10 F z (ev a) + d10 ψ z (ev a) • F z) := by
  simp only [dbarAdjF, adjL_apply, Finset.sum_neg_distrib]
end GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
