-- Prove2me | Theorems.hex_1d.hex_b6.Thm_GlobalTheory_ZJ_exists_algEquiv_lift_residue
-- name    : GlobalTheory.ZJ.exists_algEquiv_lift_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:28.811712+00:00
-- url     : https://prove2.me/theorems/1db6e69a-991c-526a-ae8a-87de2eeef2f2
-- title:
--   ZJ: exists alg Equiv lift residue
-- statement:
--   The ZJ construction uses the exists alg Equiv lift residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivLiftResiduePadicAlgCl.lean#L8-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivLiftResiduePadicAlgCl.lean#L8-L72

import Mathlib
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_d2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivLiftResiduePadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.exists_algEquiv_lift_residue (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ_[l] (PadicAlgCl l))
    (φ : kb l ≃+* kb l)
    (hφ : ∀ x : OO l, (x : PadicAlgCl l) ∈ L → φ (residue (OO l) x) = residue (OO l) x) :
    ∃ g : PadicAlgCl l ≃ₐ[L] PadicAlgCl l, ∀ x y : OO l,
      residue (OO l) y = φ (residue (OO l) x) → ‖g (x : PadicAlgCl l) - y‖ < 1 := by sorry
