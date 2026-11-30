-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.QmRowForm.qminorRow_eq_unop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:13.308849+00:00
-- url     : https://prove2.me/submissions/e8f88d1c-fe76-45ce-b2e4-c88a35656e04

import Definitions.hex_7e.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_Development
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_6f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowIncreasing
import Theorems.hex_92.hex_f0.Thm_PI_UnitaryGroupMassFormula_QmRowForm_Tm_opE
import Theorems.hex_fd.hex_8c.Thm_P2M_PI_UnitaryGroupMassFormula_QmRowForm_reverse_ofFn__9432e3f9c364
import Theorems.hex_b0.hex_b1.Thm_PI_UnitaryGroupMassFormula_QmRowForm_sign_revConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmRowForm
namespace PI.UnitaryGroupMassFormula.QmRowForm
theorem _root_.solution {A : Type*} [Ring A] [Algebra ℂ A] {n t : ℕ} (E : Fin n → Fin n → A)
    (a b : Fin t → Fin n) (u : ℂ) :
    PI.qminorRow E a b u = MulOpposite.unop (qminor (opE E) (b ∘ Fin.rev) (a ∘ Fin.rev) u) := by
  unfold PI.qminorRow Formalism.REAL.qminor
  rw [show ∀ f : Equiv.Perm (Fin t) → Aᵐᵒᵖ, MulOpposite.unop (∑ σ, f σ) = ∑ σ, MulOpposite.unop (f σ) from
    fun f => map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ).symm f Finset.univ]
  refine Fintype.sum_equiv (revConj t) _ _ (fun σ => ?_)
  rw [MulOpposite.unop_mul, MulOpposite.unop_intCast, sign_revConj, ← Int.cast_comm]
  congr 1
  rw [MulOpposite.unop_list_prod, List.map_ofFn, reverse_ofFn']
  congr 2
  funext k
  have hk : (((Fin.rev k : Fin t) : ℕ) : ℂ) = (t : ℂ) - 1 - ((k : ℕ) : ℂ) := by
    rw [Fin.val_rev, Nat.cast_sub (by have := k.isLt; omega)]
    push_cast
    ring
  have hσ : (revConj t σ) (Fin.rev k) = Fin.rev (σ k) := by
    show Fin.revPerm (σ (Fin.revPerm (Fin.rev k))) = Fin.rev (σ k)
    simp
  simp only [Function.comp_apply, Tm_opE, MulOpposite.unop_op, hσ, Fin.rev_rev, hk]
  congr 1
  ring
end PI.UnitaryGroupMassFormula.QmRowForm
