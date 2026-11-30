-- Prove2me | Theorems.hex_20.hex_60.Thm_GroundTheory_Global_HeckeCharacter_exists_mem_unitsLevel_ne_one
-- name    : GroundTheory.Global.HeckeCharacter.exists_mem_unitsLevel_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:26.2764+00:00
-- url     : https://prove2.me/theorems/20607bc4-e032-5cea-b7b3-184b3352e301
-- title:
--   Hecke Character: exists mem units Level ne one
-- statement:
--   The Hecke Character construction uses the exists mem units Level ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L245-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L245-L263

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.exists_mem_unitsLevel_ne_one {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ χ.conductor) :
    ∃ u ∈ unitsLevel v (multiplicity v.asIdeal χ.conductor - 1), χ.localComponent v u ≠ 1 := by sorry
