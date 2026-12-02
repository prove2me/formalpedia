-- Prove2me | Theorems.hex_0e.hex_a9.Thm_LateralTheory_E_ChainsDiscCoprodPf_isZero_chains_X
-- name    : LateralTheory.E.ChainsDiscCoprodPf.isZero_chains_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:10.723732+00:00
-- url     : https://prove2.me/theorems/0ea9bbb0-5f1f-50f2-8cbe-f7e0ab99c9cf
-- title:
--   Chains Disc Coprod Pf: is Zero chains X
-- statement:
--   The Chains Disc Coprod Pf construction uses the is Zero chains X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L17-L19

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChainsDiscCoprodPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.ChainsDiscCoprodPf.isZero_chains_X (E : Spc) (i : ℤ) (hi : ∀ n : ℕ, -(n : ℤ) ≠ i) :
    IsZero (((chains R).obj E).X i) := by sorry
