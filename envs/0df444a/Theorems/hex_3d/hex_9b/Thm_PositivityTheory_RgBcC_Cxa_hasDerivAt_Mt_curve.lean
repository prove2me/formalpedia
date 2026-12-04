-- Prove2me | Theorems.hex_3d.hex_9b.Thm_PositivityTheory_RgBcC_Cxa_hasDerivAt_Mt_curve
-- name    : PositivityTheory.RgBcC.Cxa.hasDerivAt_Mt_curve
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:50.183808+00:00
-- url     : https://prove2.me/theorems/3d9b28c0-6786-50e7-b704-30fc4606ecf1
-- title:
--   Cxa: has Deriv At Mt curve
-- statement:
--   The Cxa construction uses the has Deriv At Mt curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L124-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L124-L140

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

theorem PositivityTheory.RgBcC.Cxa.hasDerivAt_Mt_curve (X : Mat n) (hX : X.IsHermitian) :
    HasDerivAt (fun t : ℝ => (Mt (((1 : Mat n) + t • X)⁻¹))ᵀ)
      (Matrix.of fun r s => -((((X * hbM r * hbM s + hbM r * X * hbM s).trace).re : ℝ) : ℂ)) 0 := by sorry
