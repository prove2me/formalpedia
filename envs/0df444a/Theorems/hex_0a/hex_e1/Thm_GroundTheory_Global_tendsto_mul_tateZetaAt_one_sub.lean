-- Prove2me | Theorems.hex_0a.hex_e1.Thm_GroundTheory_Global_tendsto_mul_tateZetaAt_one_sub
-- name    : GroundTheory.Global.tendsto_mul_tateZetaAt_one_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:32.924632+00:00
-- url     : https://prove2.me/theorems/0ae10a7b-695f-58ef-884a-3a9397a88937
-- title:
--   Global: tendsto mul tate Zeta At one sub
-- statement:
--   The Global construction uses the tendsto mul tate Zeta At one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L314-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L314-L330

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
variable {χ : HeckeCharacter K} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ

theorem GroundTheory.Global.tendsto_mul_tateZetaAt_one_sub (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) :
    Tendsto (fun s ↦ (s - (1 - (τ : ℂ) * I)) * tateZetaAt w F χ s) (𝓝[≠] (1 - (τ : ℂ) * I))
      (𝓝 (((normOneClassMeasure K Set.univ).toReal : ℂ) * adelicFourier K F 0)) := by sorry
