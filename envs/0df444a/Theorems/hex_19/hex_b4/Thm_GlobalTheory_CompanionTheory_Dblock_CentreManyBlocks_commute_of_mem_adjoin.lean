-- Prove2me | Theorems.hex_19.hex_b4.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_commute_of_mem_adjoin
-- name    : GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.commute_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:31.605487+00:00
-- url     : https://prove2.me/theorems/19b45cd3-ade4-5116-9eca-016be2078aa2
-- title:
--   Centre Many Blocks: commute of mem adjoin
-- statement:
--   The Centre Many Blocks construction uses the commute of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L124-L132

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks

theorem GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.commute_of_mem_adjoin {A : Type} [Ring A] [Algebra ℂ A] {T : Set A} {x w : A}
    (h : ∀ t ∈ T, Commute t x) (hw : w ∈ Algebra.adjoin ℂ T) : Commute w x := by sorry
