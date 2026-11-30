-- Prove2me | Theorems.hex_30.hex_de.Thm_GroundTheory_Arith_Abelian_mem_cubicRoots
-- name    : GroundTheory.Arith.Abelian.mem_cubicRoots
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:30.811678+00:00
-- url     : https://prove2.me/theorems/30de5810-8af8-5f74-a7b7-5040a87ecb30
-- title:
--   Abelian: mem cubic Roots
-- statement:
--   The Abelian construction uses the mem cubic Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L41-L48

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]

theorem GroundTheory.Arith.Abelian.mem_cubicRoots {a b c d t : k} (ha : a ≠ 0) (h : a * t ^ 3 + b * t ^ 2 + c * t + d = 0) :
    t ∈ cubicRoots a b c d := by sorry
