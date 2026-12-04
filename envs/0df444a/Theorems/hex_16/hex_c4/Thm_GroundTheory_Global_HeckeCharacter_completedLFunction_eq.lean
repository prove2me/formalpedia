-- Prove2me | Theorems.hex_16.hex_c4.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq
-- name    : GroundTheory.Global.HeckeCharacter.completedLFunction_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:12.208573+00:00
-- url     : https://prove2.me/theorems/16c48f51-c568-5029-8bf1-423e3556cb5f
-- title:
--   Hecke Character: completed LFunction eq
-- statement:
--   The Hecke Character construction uses the completed LFunction eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L27-L33

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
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
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.completedLFunction_eq {s : ℂ} (hs : 1 < s.re) :
    χ.completedLFunction s =
      (χ.discrNormConductor : ℂ) ^ (s / 2) * χ.gammaFactor s * χ.LFunction s := by sorry
