-- Prove2me | Theorems.hex_34.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_CenScal_mi___055e2b19ef45
-- name    : P2M_GlobalTheory_CompanionTheory_PairMult_CenScal_mi___055e2b19ef45
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:45:54.711248+00:00
-- url     : https://prove2.me/theorems/3480a8f7-8d82-56ac-9ce9-a5d52abf55b5
-- title:
--   P2 M Global Theory Companion Theory Pair Mult Cen Scal mi   055e2b19ef45: P2 M Global Theory Companion Theory Pair Mult Cen Scal mi   055e2b19ef45
-- statement:
--   The P2 M Global Theory Companion Theory Pair Mult Cen Scal mi   055e2b19ef45 construction uses the P2 M Global Theory Companion Theory Pair Mult Cen Scal mi   055e2b19ef45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L201-L203

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {M : ℕ} (d : Fin M → ℕ)

theorem P2M_GlobalTheory_CompanionTheory_PairMult_CenScal_mi___055e2b19ef45 (i : Fin M) (Z : Gl (d i)) : mi d i (ι ℂ Z) = ι ℂ (DirectSum.of (fun i => Gl (d i)) i Z) := by sorry

alias «GlobalTheory».«CompanionTheory».«PairMult».«CenScal».«mi_ι» := P2M_GlobalTheory_CompanionTheory_PairMult_CenScal_mi___055e2b19ef45
