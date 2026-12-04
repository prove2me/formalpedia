-- Prove2me | Theorems.hex_16.hex_f2.Thm_GroundTheory_Arith_Abelian_trace_endTate
-- name    : GroundTheory.Arith.Abelian.trace_endTate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:39.019503+00:00
-- url     : https://prove2.me/theorems/16f204d1-8fcf-5d57-b023-2424df0a9e2c
-- title:
--   Abelian: trace end Tate
-- statement:
--   The Abelian construction uses the trace end Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L223-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L223-L233

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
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
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}

theorem GroundTheory.Arith.Abelian.trace_endTate (hℓF : (ℓ : F) ≠ 0) (a : isogEnd E) :
    LinearMap.trace ℤ_[ℓ] _ (endTate ℓ a) = ((1 + homDeg a - homDeg (1 - a) : ℤ) : ℤ_[ℓ]) := by sorry
