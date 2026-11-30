-- Prove2me | solution 1 for GlobalTheory.CompactHarm.row_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:45:40.795736+00:00
-- url     : https://prove2.me/submissions/5a282acb-0475-450b-aa20-c07bc7f783a5

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_rowAdd_invariant_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution [DecidableEq σ] (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (P : MvPolynomial σ ℂ) {a b : Fin k} (hab : a < b) :
    rowOp ℂ z a b P = 0 ↔ ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ i, if s = z (b, i) then C t * X (z (a, i)) else 0) P = P := by
  rw [rowOp_apply]
  exact (rowAdd_invariant_iff (fun k => z (a, k)) (fun k => z (b, k))
      (fun k l e => by simpa using hz e)
      (fun k l e => hab.ne (congrArg Prod.fst (hz e))) P).out 2 1
end GlobalTheory.CompactHarm
