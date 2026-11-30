-- Prove2me | Theorems.hex_11.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda
-- name    : P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:18.034932+00:00
-- url     : https://prove2.me/theorems/119b29a1-6b47-5fb2-9592-135c788eabf7
-- title:
--   P2 M Ground Theory Heights  Heights ma Dens cons One 6a167f187dda: P2 M Ground Theory Heights  Heights ma Dens cons One 6a167f187dda
-- statement:
--   The P2 M Ground Theory Heights  Heights ma Dens cons One 6a167f187dda construction uses the P2 M Ground Theory Heights  Heights ma Dens cons One 6a167f187dda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L156-L164

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda {e : ℕ} (y : Fin e → ℂ) (s : (Fin e → ℂ) → Fin (e + 1) → ℂ)
    (hs : s =ᶠ[𝓝 y] fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ)) :
    ReciprocityTheory.AnForm.maDens
        (fun k => (fun (_ : Fin e) x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) k ∘ s) y =
      fsChartDens e y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«maDens_consOne» := P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda
