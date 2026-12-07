-- Prove2me | Theorems.hex_0c.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Rows_jacobiSym_neg_eq_of_mod_four_ceff7cc2b6f6
-- name    : P2M_GroundTheory_Heights__Heights_Rows_jacobiSym_neg_eq_of_mod_four_ceff7cc2b6f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:02.23003+00:00
-- url     : https://prove2.me/theorems/0ca47333-bc92-5569-a05a-058f387a0f0f
-- title:
--   P2 M Ground Theory Heights  Heights Rows jacobi Sym neg eq of mod four ceff7cc2b6f6: P2 M Ground Theory Heights  Heights Rows jacobi Sym neg eq of mod four ceff7cc2b6f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Rows jacobi Sym neg eq of mod four ceff7cc2b6f6 construction uses the P2 M Ground Theory Heights  Heights Rows jacobi Sym neg eq of mod four ceff7cc2b6f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfZetaFactor.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfZetaFactor.lean#L10-L17

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_01.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfDiscr
import Definitions.hex_91.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfZetaFactor
import Definitions.hex_45.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_PSqfZetaFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Rows

theorem P2M_GroundTheory_Heights__Heights_Rows_jacobiSym_neg_eq_of_mod_four_ceff7cc2b6f6 {p d : ℕ} (hp : Odd p) (hd4 : d % 4 = 3) :
    jacobiSym (-(d : ℤ)) p = jacobiSym p d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Rows».«jacobiSym_neg_eq_of_mod_four» := P2M_GroundTheory_Heights__Heights_Rows_jacobiSym_neg_eq_of_mod_four_ceff7cc2b6f6
