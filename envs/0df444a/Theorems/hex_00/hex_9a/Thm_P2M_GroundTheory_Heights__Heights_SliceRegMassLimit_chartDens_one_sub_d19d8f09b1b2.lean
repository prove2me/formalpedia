-- Prove2me | Theorems.hex_00.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_chartDens_one_sub_d19d8f09b1b2
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_chartDens_one_sub_d19d8f09b1b2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:36.125626+00:00
-- url     : https://prove2.me/theorems/009aa049-ce29-5b46-9870-fe35f3deee6d
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Limit chart Dens one sub d19d8f09b1b2: P2 M Ground Theory Heights  Heights Slice Reg Mass Limit chart Dens one sub d19d8f09b1b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Limit chart Dens one sub d19d8f09b1b2 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Limit chart Dens one sub d19d8f09b1b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassLimit.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassLimit.lean#L25-L33

import Mathlib
import Definitions.hex_5a.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassLimit
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_9d.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_3f.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceComponents
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_61.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassLimit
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassLimit

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_chartDens_one_sub_d19d8f09b1b2 {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin k) (Fin n) ℂ}
    (hfin : ∀ y, (fibre J A y).Finite) (f : (Fin n → ℂ) → ℝ) (φ : Fin k → (Fin n → ℂ) → ℝ) :
    chartDens J A (fun x => 1 - f x) φ = chartDens J A (fun _ => 1) φ - chartDens J A f φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassLimit».«chartDens_one_sub» := P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_chartDens_one_sub_d19d8f09b1b2
