-- Prove2me | Theorems.hex_04.hex_66.Thm_UpperTheory_Esk_KernelSeriesConvergence_kap_split
-- name    : UpperTheory.Esk.KernelSeriesConvergence.kap_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:03.475944+00:00
-- url     : https://prove2.me/theorems/0466fe4c-3ddc-426c-9655-c96cca6e3a02
-- title:
--   Kernel Series Convergence: kap split
-- statement:
--   The Kernel Series Convergence construction uses the kap split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L33-L42

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_ae.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelSeriesConvergence
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]

theorem UpperTheory.Esk.KernelSeriesConvergence.kap_split (k : I → ℕ) (z w : X I) :
    Kap k z w = (Kap k z w * ∏ v, (|(z v).1.im| / |(w v).1.im|) ^ ((1 : ℝ) / 2)) *
      ((∏ v, |(w v).1.im|) / ∏ v, |(z v).1.im|) ^ ((1 : ℝ) / 2) := by sorry
