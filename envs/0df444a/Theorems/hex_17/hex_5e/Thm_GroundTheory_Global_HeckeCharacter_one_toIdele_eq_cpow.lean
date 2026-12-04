-- Prove2me | Theorems.hex_17.hex_5e.Thm_GroundTheory_Global_HeckeCharacter_one_toIdele_eq_cpow
-- name    : GroundTheory.Global.HeckeCharacter.one_toIdele_eq_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:23:28.202518+00:00
-- url     : https://prove2.me/theorems/175ea9c8-0bc1-52c3-925d-cdb12ed8dee1
-- title:
--   Hecke Character: one to Idele eq cpow
-- statement:
--   The Hecke Character construction uses the one to Idele eq cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L17-L19

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter

theorem GroundTheory.Global.HeckeCharacter.one_toIdele_eq_cpow (x : IdeleGroup K) :
    ((1 : HeckeCharacter K).toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := by sorry
