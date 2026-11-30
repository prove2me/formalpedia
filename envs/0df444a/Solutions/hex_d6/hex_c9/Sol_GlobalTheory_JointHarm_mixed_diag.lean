-- Prove2me | solution 1 for GlobalTheory.JointHarm.mixed_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:53:34.831659+00:00
-- url     : https://prove2.me/submissions/b09123fa-51ac-4606-9667-5a1093d17cdb

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_8a.hex_5c.Thm_GlobalTheory_JointHarm_colOp_monomial
import Theorems.hex_4e.hex_d8.Thm_GlobalTheory_JointHarm_iSup_eigenspace_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {k l n : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) :
    ⨆ κ : Fin n → ℤ, (⨅ i, Module.End.eigenspace (mixedOp ℂ z y i i) (κ i : ℂ)) = ⊤ :=
  iSup_eigenspace_eq_top _ (fun m t => ∑ a, (m (z (a, t)) : ℤ) - ∑ a, (m (y (a, t)) : ℤ))
    fun m t => by
      rw [mixedOp, LinearMap.sub_apply, colOp_monomial, colOp_monomial, ← sub_smul, Int.cast_sub]
end GlobalTheory.JointHarm
