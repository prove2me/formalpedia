-- Prove2me | solution 2 for GroundTheory.Global.HeckeCharacter.normalizedLFunction_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:34.03683+00:00
-- url     : https://prove2.me/submissions/9ce47006-4251-4c6d-b179-8b2da2bf0bd8

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Theorems.hex_1b.hex_0d.Thm_GroundTheory_Global_HeckeCharacter_LFunction_eq_mul_completedLFunction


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
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) : χ.normalizedLFunction s = χ.LFunction s :=
  (χ.LFunction_eq_mul_completedLFunction hs).symm
end GroundTheory.Global.HeckeCharacter
