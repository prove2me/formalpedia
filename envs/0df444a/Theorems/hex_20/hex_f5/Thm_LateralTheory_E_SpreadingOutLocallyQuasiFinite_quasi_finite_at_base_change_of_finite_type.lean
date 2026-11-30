-- Prove2me | Theorems.hex_20.hex_f5.Thm_LateralTheory_E_SpreadingOutLocallyQuasiFinite_quasi_finite_at_base_change_of_finite_type
-- name    : LateralTheory.E.SpreadingOutLocallyQuasiFinite.quasi_finite_at_base_change_of_finite_type
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:12.547114+00:00
-- url     : https://prove2.me/theorems/20f53b56-b56a-5b97-a444-75a9db778498
-- title:
--   Spreading Out Locally Quasi Finite: quasi finite at base change of finite type
-- statement:
--   The Spreading Out Locally Quasi Finite construction uses the quasi finite at base change of finite type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutLocallyQuasiFinite.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutLocallyQuasiFinite.lean#L21-L32

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutLocallyQuasiFinite

theorem LateralTheory.E.SpreadingOutLocallyQuasiFinite.quasi_finite_at_base_change_of_finite_type : LeafQFAtBaseChange := by sorry
