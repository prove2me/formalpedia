-- Prove2me | Theorems.hex_42.hex_ef.Thm_UpperTheory_Esk_KernelLevelTransform_tm_center
-- name    : UpperTheory.Esk.KernelLevelTransform.tm_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:15.050372+00:00
-- url     : https://prove2.me/theorems/42efe202-8e2a-5bb3-97e7-47728dd57add
-- title:
--   Kernel Level Transform: tm center
-- statement:
--   The Kernel Level Transform construction uses the tm center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L116-L126

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelLevelTransform.tm_center (hB : B1b) (k : I → ℕ) (hc : D.Compat k) (ω : D.Om) (w : X I) (p : X I × Gf) (g c : GL (Fin 2) F)
    (hcc : c ∈ Subgroup.center (GL (Fin 2) F)) : tm D k ω w p (g * c) = tm D k ω w p g := by sorry
