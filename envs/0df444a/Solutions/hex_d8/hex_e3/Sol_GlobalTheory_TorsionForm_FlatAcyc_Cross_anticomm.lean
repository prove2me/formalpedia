-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.Cross.anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:49.410296+00:00
-- url     : https://prove2.me/submissions/84854499-eff7-418b-8431-6c79081196ad

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_TorsionForm_FlatAcyc_dzb_bijective
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_a1.hex_1e.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_contr_of_ne
import Theorems.hex_8d.hex_78.Thm_GlobalTheory_TorsionForm_wedge_contr_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross
namespace GlobalTheory.TorsionForm.FlatAcyc.Cross
theorem _root_.solution {g : ℕ} (c d : Fin g) (Y : Ext (0 + 0 + g)) :
    wedge (dzb 0 d) (contr (dzb 0 c) Y) + contr (dzb 0 c) (wedge (dzb 0 d) Y) =
      if c = d then Y else 0 := by
  split_ifs with h
  · subst h; exact wedge_contr_add _ _
  · rw [wedge_contr_of_ne (fun e => h (dzb_bijective.1 e).symm)]; simp
end GlobalTheory.TorsionForm.FlatAcyc.Cross
