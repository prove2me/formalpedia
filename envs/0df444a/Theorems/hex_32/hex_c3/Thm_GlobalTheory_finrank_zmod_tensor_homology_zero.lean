-- Prove2me | Theorems.hex_32.hex_c3.Thm_GlobalTheory_finrank_zmod_tensor_homology_zero
-- name    : GlobalTheory.finrank_zmod_tensor_homology_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:50:58.419809+00:00
-- url     : https://prove2.me/theorems/32c3e61b-ba43-44c3-805c-a34bd335f5bf
-- title:
--   Global Theory: finrank zmod tensor homology zero
-- statement:
--   The Global Theory construction uses the finrank zmod tensor homology zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankZmodTensorHomologyZeroOfNoPTorsion.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankZmodTensorHomologyZeroOfNoPTorsion.lean#L83-L97

import Mathlib
import Definitions.hex_ae.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankZmodTensorHomologyZeroOfNoPTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open GlobalTheory

theorem GlobalTheory.finrank_zmod_tensor_homology_zero :
    ∀ (C : CochainComplex (ModuleCat.{0} ℤ) ℕ) (p : ℕ) [Fact p.Prime],
      (∀ (x : C.X 0), (p : ℤ) • x = 0 → x = 0) → Module.Finite ℤ (C.homology 0) →
      Module.finrank (ZMod p) (TensorProduct ℤ (ZMod p) (C.homology 0)) =
        Module.finrank ℤ (C.homology 0) := by sorry
