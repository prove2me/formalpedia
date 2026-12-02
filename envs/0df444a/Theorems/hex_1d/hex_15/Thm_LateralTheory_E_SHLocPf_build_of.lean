-- Prove2me | Theorems.hex_1d.hex_15.Thm_LateralTheory_E_SHLocPf_build_of
-- name    : LateralTheory.E.SHLocPf.build_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:24.549637+00:00
-- url     : https://prove2.me/theorems/1d153687-f8db-5f1c-b13c-d4232bf3965d
-- title:
--   SHLoc Pf: build of
-- statement:
--   The SHLoc Pf construction uses the build of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L56-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHLocPf.lean#L56-L92

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.SHLocPf

theorem LateralTheory.E.SHLocPf.build_of (hC : Colim) : Build := by sorry
