-- Prove2me | Theorems.hex_18.hex_8e.Thm_UpperTheory_Esk_KernelInverseSymmetry_cK_nonneg
-- name    : UpperTheory.Esk.KernelInverseSymmetry.cK_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:45.2438+00:00
-- url     : https://prove2.me/theorems/188e4e87-16e5-40f9-83f9-56cd6eb8fa4e
-- title:
--   Kernel Inverse Symmetry: c K nonneg
-- statement:
--   The Kernel Inverse Symmetry construction uses the c K nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L19-L22

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelInverseSymmetry.cK_nonneg (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) : 0 ≤ cK k := by sorry
