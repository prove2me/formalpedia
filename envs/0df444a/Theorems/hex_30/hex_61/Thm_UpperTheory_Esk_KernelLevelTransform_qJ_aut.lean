-- Prove2me | Theorems.hex_30.hex_61.Thm_UpperTheory_Esk_KernelLevelTransform_qJ_aut
-- name    : UpperTheory.Esk.KernelLevelTransform.qJ_aut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:23.980152+00:00
-- url     : https://prove2.me/theorems/3061ed51-a920-4db9-879f-87584aaebe9d
-- title:
--   Kernel Level Transform: q J aut
-- statement:
--   The Kernel Level Transform construction uses the q J aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L134-L141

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

theorem UpperTheory.Esk.KernelLevelTransform.qJ_aut (hB : B1b) (k : I → ℕ) (γ g : GL (Fin 2) F) (z w : X I) :
    qq k (D.act γ z) (D.act (γ * g) w) * D.J k (γ * g) w = D.J k γ z * (qq k z (D.act g w) * D.J k g w) := by sorry
