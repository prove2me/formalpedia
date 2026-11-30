-- Prove2me | solution 1 for GlobalTheory.JointHarm.mem_harm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:45:21.297759+00:00
-- url     : https://prove2.me/submissions/b764b6c3-fdf4-4867-971e-f0e440bf0519

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_JointHarm_lowering_iff
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e4.hex_21.Thm_GlobalTheory_JointHarm_minusPart_fockAct2_offDiagonal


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
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
namespace GlobalTheory.JointHarm
theorem _root_.solution (P : Pol p q r s) : (∀ Z : Mat r s, IsPC Z → minusPart (fockAct2 p q r s Z) P = 0) ↔
    P ∈ harmSub (zA id) (zB id) ⊓ harmSub (zC id) (zD id) := by
  rw [← lowering_iff]
  exact forall₂_congr fun Z hZ => by rw [minusPart_fockAct2_offDiagonal hZ]; rfl
end GlobalTheory.JointHarm
