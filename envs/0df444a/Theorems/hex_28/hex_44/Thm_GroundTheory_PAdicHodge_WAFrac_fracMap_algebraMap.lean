-- Prove2me | Theorems.hex_28.hex_44.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_algebraMap
-- name    : GroundTheory.PAdicHodge.WAFrac.fracMap_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:34:54.933751+00:00
-- url     : https://prove2.me/theorems/2844f5c7-fc5d-510e-9ef9-fee20fd97877
-- title:
--   WAFrac: frac Map algebra Map
-- statement:
--   The WAFrac construction uses the frac Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L27-L29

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

theorem GroundTheory.PAdicHodge.WAFrac.fracMap_algebraMap (f : R →+* R) (hf : Function.Injective f) (x : R) :
    fracMap f hf (algebraMap R (FractionRing R) x) = algebraMap R (FractionRing R) (f x) := by sorry
