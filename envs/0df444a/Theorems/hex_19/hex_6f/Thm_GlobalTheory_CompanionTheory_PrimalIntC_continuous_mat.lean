-- Prove2me | Theorems.hex_19.hex_6f.Thm_GlobalTheory_CompanionTheory_PrimalIntC_continuous_mat
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.continuous_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:38.185979+00:00
-- url     : https://prove2.me/theorems/196f14c0-99a8-5014-8cc1-bfbb0f117875
-- title:
--   Primal Int C: continuous mat
-- statement:
--   The Primal Int C construction uses the continuous mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L60-L68

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC

theorem GlobalTheory.CompanionTheory.PrimalIntC.continuous_mat :
    Continuous fun r : M22 × (Fin 2 → ℂ) =>
      (Matrix.of.symm (Matrix.of r.1 * blk r.2 * ((1 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)) : M23) := by sorry
