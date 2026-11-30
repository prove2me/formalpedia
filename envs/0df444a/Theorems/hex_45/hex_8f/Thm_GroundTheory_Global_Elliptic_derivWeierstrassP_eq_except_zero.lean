-- Prove2me | Theorems.hex_45.hex_8f.Thm_GroundTheory_Global_Elliptic_derivWeierstrassP_eq_except_zero
-- name    : GroundTheory.Global.Elliptic.derivWeierstrassP_eq_except_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T06:14:50.335985+00:00
-- url     : https://prove2.me/theorems/458f2736-36bb-5117-91bf-34e8b11097f1
-- title:
--   Elliptic: deriv Weierstrass P eq except zero
-- statement:
--   The Elliptic construction uses the deriv Weierstrass P eq except zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/UniformizationAddition.lean#L118-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/UniformizationAddition.lean#L118-L124

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_e3.hex_d2.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticDegree
import Definitions.hex_db.hex_99.Def_GroundTheory_GlobalFields_ComplexMultiplication_Uniformization
import Definitions.hex_5f.hex_08.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationAddition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.derivWeierstrassP_eq_except_zero (z : ℂ) :
    ℘'[L] z = ℘'[L - (0 : ℂ)] z - 2 / z ^ 3 := by sorry
