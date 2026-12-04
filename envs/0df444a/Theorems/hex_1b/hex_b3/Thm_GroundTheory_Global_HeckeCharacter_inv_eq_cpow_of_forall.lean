-- Prove2me | Theorems.hex_1b.hex_b3.Thm_GroundTheory_Global_HeckeCharacter_inv_eq_cpow_of_forall
-- name    : GroundTheory.Global.HeckeCharacter.inv_eq_cpow_of_forall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:31:52.432983+00:00
-- url     : https://prove2.me/theorems/1bb3836c-5ea5-5d70-80b6-45392cc8f341
-- title:
--   Hecke Character: inv eq cpow of forall
-- statement:
--   The Hecke Character construction uses the inv eq cpow of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremScaling.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremScaling.lean#L113-L119

import Mathlib
import Definitions.hex_e1.hex_a3.Def_GroundTheory_GlobalFields_TateThesis_TateMainUnique
import Definitions.hex_27.hex_78.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourier
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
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
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.inv_eq_cpow_of_forall {τ : ℝ}
    (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)) :
    ∀ x : IdeleGroup K,
      ((χ⁻¹).toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ (((-τ : ℝ) : ℂ) * I) := by sorry
