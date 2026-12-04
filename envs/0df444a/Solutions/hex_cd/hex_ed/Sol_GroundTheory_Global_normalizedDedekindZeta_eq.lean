-- Prove2me | solution 1 for GroundTheory.Global.normalizedDedekindZeta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:43:26.199795+00:00
-- url     : https://prove2.me/submissions/d66c2a73-a502-4557-842a-54feb218f90d

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_22.hex_96.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_one
import Theorems.hex_af.hex_37.Thm_GroundTheory_Global_HeckeCharacter_gammaFactor_one
import Theorems.hex_1b.hex_0d.Thm_GroundTheory_Global_HeckeCharacter_LFunction_eq_mul_completedLFunction
import Theorems.hex_ed.hex_82.Thm_GroundTheory_Global_HeckeCharacter_LFunction_one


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
open HeckeCharacter
variable (K)
namespace GroundTheory.Global
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) : normalizedDedekindZeta K s = dedekindZeta K s := by
  have h := (1 : HeckeCharacter K).LFunction_eq_mul_completedLFunction hs
  rw [LFunction_one, discrNormConductor_one, gammaFactor_one] at h
  exact h.symm
end GroundTheory.Global
