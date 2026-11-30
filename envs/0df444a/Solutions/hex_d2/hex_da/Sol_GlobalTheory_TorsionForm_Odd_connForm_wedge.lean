-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.connForm_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:17.493807+00:00
-- url     : https://prove2.me/submissions/d964c22b-3a8f-46be-bed8-04eb2d9ab98c

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Theorems.hex_23.hex_3b.Thm_GlobalTheory_TorsionForm_Odd_wedge_wedge
import Theorems.hex_eb.hex_1c.Thm_GlobalTheory_TorsionForm_Odd_contr_wedge
import Theorems.hex_e2.hex_97.Thm_GlobalTheory_TorsionForm_Odd_wedge_neg
import Theorems.hex_aa.hex_7b.Thm_GlobalTheory_TorsionForm_Odd_wedge_sum
import Theorems.hex_7d.hex_fd.Thm_GlobalTheory_TorsionForm_Odd_dzb_ne
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E) (k : Fin (n + n))
    (w : Ext (n + n + g)) :
    connForm τ b v (wedge (k.castAdd g) w) = wedge (k.castAdd g) (connForm τ b v w) := by
  simp only [connForm, contr_wedge (dzb_ne k _), wedge_neg, wedge_wedge (dzb n _) (k.castAdd g),
    neg_neg, wedge_sum, wedge_smul]
end GlobalTheory.TorsionForm.Odd
