-- Prove2me | Theorems.hex_18.hex_06.Thm_PositivityTheory_RgBcC_Cxa_sum_symm_anticomm
-- name    : PositivityTheory.RgBcC.Cxa.sum_symm_anticomm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:27.732345+00:00
-- url     : https://prove2.me/theorems/1806e569-0767-5686-9cd8-51e231b4903f
-- title:
--   Cxa: sum symm anticomm
-- statement:
--   The Cxa construction uses the sum symm anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L32-L44

import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxa.sum_symm_anticomm {ι R : Type} [Fintype ι] [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    (T : ι → ι → ℂ) (hT : ∀ i j, T i j = T j i) (A : ι → R) (hA : ∀ i j, A i * A j = -(A j * A i)) :
    ∑ i, ∑ j, T i j • (A i * A j) = 0 := by sorry
