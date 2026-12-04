-- Prove2me | Theorems.hex_2c.hex_64.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_iterate
-- name    : GroundTheory.PAdicHodge.WAFrac.fracMap_iterate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:33:55.989975+00:00
-- url     : https://prove2.me/theorems/2c6408a2-0509-5e74-bb34-1d738a7f5d25
-- title:
--   WAFrac: frac Map iterate
-- statement:
--   The WAFrac construction uses the frac Map iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L39-L43

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]

theorem GroundTheory.PAdicHodge.WAFrac.fracMap_iterate (f : R →+* R) (hf : Function.Injective f) (n : ℕ) (x : R) :
    (fracMap f hf)^[n] (algebraMap R (FractionRing R) x) = algebraMap R (FractionRing R) (f^[n] x) := by sorry
