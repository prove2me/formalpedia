-- Prove2me | Theorems.hex_2c.hex_4c.Thm_GroundTheory_Global_Modulus_finiteEmbedding_mem_congruenceSubgroup_iff
-- name    : GroundTheory.Global.Modulus.finiteEmbedding_mem_congruenceSubgroup_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:02.215407+00:00
-- url     : https://prove2.me/theorems/2c4ccc2d-b77d-55e4-bf45-2ae17afb67c4
-- title:
--   Modulus: finite Embedding mem congruence Subgroup iff
-- statement:
--   The Modulus construction uses the finite Embedding mem congruence Subgroup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L20-L35

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)

theorem GroundTheory.Global.Modulus.finiteEmbedding_mem_congruenceSubgroup_iff (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    finiteEmbedding v u ∈ 𝔪.congruenceSubgroup ↔ u ∈ unitsLevel v (𝔪.exponent v) := by sorry
