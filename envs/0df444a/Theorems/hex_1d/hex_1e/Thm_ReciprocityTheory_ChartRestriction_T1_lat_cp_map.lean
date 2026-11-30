-- Prove2me | Theorems.hex_1d.hex_1e.Thm_ReciprocityTheory_ChartRestriction_T1_lat_cp_map
-- name    : ReciprocityTheory.ChartRestriction.T1.lat_cp_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:58:40.010413+00:00
-- url     : https://prove2.me/theorems/1d1eb758-d03d-4a33-b5e8-5945084ab3e8
-- title:
--   T1: lat cp map
-- statement:
--   The T1 construction uses the lat cp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L47-L60

import Mathlib
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.T1.lat_cp_map (θ : 𝓞 E) :
    (lat_cp θ).map (algebraMap ℤ ℚ) = LinearMap.charpoly (Algebra.lmul ℚ E (θ : E)) := by sorry
