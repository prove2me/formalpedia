-- Prove2me | solution 1 for LevelTowerAlt.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:56:00.565194+00:00
-- url     : https://prove2.me/submissions/6e1cfd42-49eb-41e9-bd3b-0219e9da6892

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)
namespace LevelTowerAlt
theorem _root_.solution (s : 𝓞 E →+* ℂ) (x : W) :
    proj ρ s x = ∑ j, coef j s • ρ (RingOfIntegers.basis E j) x := by
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply]
end LevelTowerAlt
