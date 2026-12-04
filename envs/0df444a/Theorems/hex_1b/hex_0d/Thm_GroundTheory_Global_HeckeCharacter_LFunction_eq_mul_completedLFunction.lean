-- Prove2me | Theorems.hex_1b.hex_0d.Thm_GroundTheory_Global_HeckeCharacter_LFunction_eq_mul_completedLFunction
-- name    : GroundTheory.Global.HeckeCharacter.LFunction_eq_mul_completedLFunction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:19.642531+00:00
-- url     : https://prove2.me/theorems/1b0d1e84-c72d-5628-bb21-70d289842966
-- title:
--   Hecke Character: LFunction eq mul completed LFunction
-- statement:
--   The Hecke Character construction uses the LFunction eq mul completed LFunction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L34-L40

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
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

theorem GroundTheory.Global.HeckeCharacter.LFunction_eq_mul_completedLFunction {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = (χ.discrNormConductor : ℂ) ^ (-(s / 2)) * (χ.gammaFactor s)⁻¹ *
      χ.completedLFunction s := by sorry
