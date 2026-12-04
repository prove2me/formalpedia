-- Prove2me | Theorems.hex_39.hex_00.Thm_GlobalTheory_T_fundamental_domain_symplectic_preimage
-- name    : GlobalTheory.T.fundamental_domain_symplectic_preimage
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:26:26.861817+00:00
-- url     : https://prove2.me/theorems/3900793a-5da5-43e8-8a3d-5a7251e2dc3e
-- title:
--   T: fundamental domain symplectic preimage
-- statement:
--   The T construction uses the fundamental domain symplectic preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimageStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimageStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_36.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fundamental_domain_symplectic_preimage : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (γ : Sp g) (D : Set (Fl g)), IsAddFundamentalDomain (latAct M γ) D volume → IsAddFundamentalDomain M ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) volume := by sorry
