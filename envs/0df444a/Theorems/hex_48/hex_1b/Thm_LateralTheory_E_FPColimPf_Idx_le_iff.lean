-- Prove2me | Theorems.hex_48.hex_1b.Thm_LateralTheory_E_FPColimPf_Idx_le_iff
-- name    : LateralTheory.E.FPColimPf.Idx.le_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:31.160556+00:00
-- url     : https://prove2.me/theorems/481b6149-c690-5f34-8e1a-4662c5076e74
-- title:
--   Idx: le iff
-- statement:
--   The Idx construction uses the le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L28-L28

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
variable {R A}

theorem LateralTheory.E.FPColimPf.Idx.le_iff {i j : Idx R A} : i ≤ j ↔ i.s ⊆ j.s ∧ i.T ⊆ j.T := by sorry
