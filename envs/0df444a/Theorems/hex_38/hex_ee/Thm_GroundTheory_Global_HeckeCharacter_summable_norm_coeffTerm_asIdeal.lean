-- Prove2me | Theorems.hex_38.hex_ee.Thm_GroundTheory_Global_HeckeCharacter_summable_norm_coeffTerm_asIdeal
-- name    : GroundTheory.Global.HeckeCharacter.summable_norm_coeffTerm_asIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:08:59.759211+00:00
-- url     : https://prove2.me/theorems/38ee53c5-039c-5a0f-85e9-4e7826c6c349
-- title:
--   Hecke Character: summable norm coeff Term as Ideal
-- statement:
--   The Hecke Character construction uses the summable norm coeff Term as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L43-L45

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.summable_norm_coeffTerm_asIdeal {s : ℝ} (hs : 1 < s) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖χ.coeffTerm (s : ℂ) v.asIdeal‖ := by sorry
