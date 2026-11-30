-- Prove2me | Theorems.hex_1e.hex_54.Thm_LateralTheory_E_RelNormPf_RelNorm_of
-- name    : LateralTheory.E.RelNormPf.RelNorm_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:19.164992+00:00
-- url     : https://prove2.me/theorems/1e540c90-7bc8-5dcd-a504-8accd511a1d5
-- title:
--   Rel Norm Pf: Rel Norm of
-- statement:
--   The Rel Norm Pf construction uses the Rel Norm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPf.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPf.lean#L41-L41

import Definitions.hex_d0.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfAff
import Definitions.hex_19.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.RelNorm_of : LateralTheory.E.SteinPf.RelNorm := by sorry
