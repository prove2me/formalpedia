-- Prove2me | Theorems.hex_12.hex_6f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eu
-- name    : GlobalTheory.CompanionTheory.PairMult.CenScal.mem_of_eu
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:45:43.688239+00:00
-- url     : https://prove2.me/theorems/126fbfed-c0a4-528e-b379-d9b493630542
-- title:
--   Cen Scal: mem of eu
-- statement:
--   The Cen Scal construction uses the mem of eu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L150-L155

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open Formalism.REAL (GlRel qdet qminor Tm)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CenScal
variable {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra

theorem GlobalTheory.CompanionTheory.PairMult.CenScal.mem_of_eu {m : ℕ} (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (Gl m))) (h : ∀ p q, eu m p q ∈ S)
    (a : UniversalEnvelopingAlgebra ℂ (Gl m)) : a ∈ S := by sorry
