-- Prove2me | Theorems.hex_0f.hex_f6.Thm_GlobalTheory_EtC_cpow_zero
-- name    : GlobalTheory.EtC.cpow_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:53:50.952965+00:00
-- url     : https://prove2.me/theorems/0ff6cabb-fdb2-55b6-bcd3-38d8f7e0abc6
-- title:
--   Et C: cpow zero
-- statement:
--   The Et C construction uses the cpow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullHlComp.lean#L121-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullHlComp.lean#L121-L121

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.cpow_zero (q : ℕ) {E : Spc} (x : Ht q E 2 1) : cpow q x 0 = (one q E).cast (by simp) (by simp) := by sorry
