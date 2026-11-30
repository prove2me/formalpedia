-- Prove2me | Theorems.hex_38.hex_11.Thm_LevelTowerAlt_proj_indep
-- name    : LevelTowerAlt.proj_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:22.271983+00:00
-- url     : https://prove2.me/theorems/38117a21-11f1-5fb9-a04f-8d5b65ca2891
-- title:
--   Level Tower Alt: proj indep
-- statement:
--   The Level Tower Alt construction uses the proj indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L446-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L446-L527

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)

theorem LevelTowerAlt.proj_indep {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (s : 𝓞 E →+* ℂ) {r : ℕ} {v : Fin r → Λ}
    (hv : ∀ a, v a ∈ I) (hli : LinearIndependent (𝓞 E) v) :
    LinearIndependent ℂ fun a => proj R.B s (R.P (v a)) := by sorry
