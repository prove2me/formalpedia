-- Prove2me | Theorems.hex_2b.hex_49.Thm_ReciprocityTheory_ChartRestriction_T1_lat_charpoly_lmul_field
-- name    : ReciprocityTheory.ChartRestriction.T1.lat_charpoly_lmul_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:59:12.361725+00:00
-- url     : https://prove2.me/theorems/2b499a9b-ba17-4780-9e84-60393cca2b31
-- title:
--   T1: lat charpoly lmul field
-- statement:
--   The T1 construction uses the lat charpoly lmul field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L24-L38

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

theorem ReciprocityTheory.ChartRestriction.T1.lat_charpoly_lmul_field {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F] (x : F) :
    LinearMap.charpoly (Algebra.lmul K F x) = (minpoly K x) ^ Module.finrank (IntermediateField.adjoin K {x}) F := by sorry
