-- Prove2me | Theorems.hex_24.hex_b8.Thm_P2M_PositivityTheory_RgBcC_Cxa_hasDerivAt_entry__2aba517c7eb4
-- name    : P2M_PositivityTheory_RgBcC_Cxa_hasDerivAt_entry__2aba517c7eb4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:44.140256+00:00
-- url     : https://prove2.me/theorems/24b858c0-99be-5fce-a2df-9d34ae18b87d
-- title:
--   P2 M Positivity Theory Rg Bc C Cxa has Deriv At entry  2aba517c7eb4: P2 M Positivity Theory Rg Bc C Cxa has Deriv At entry  2aba517c7eb4
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxa has Deriv At entry  2aba517c7eb4 construction uses the P2 M Positivity Theory Rg Bc C Cxa has Deriv At entry  2aba517c7eb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/HasDerivAtConjTranspose.lean#L115-L122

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

theorem P2M_PositivityTheory_RgBcC_Cxa_hasDerivAt_entry__2aba517c7eb4 {ι : Type} [Fintype ι] {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t := by sorry

alias «PositivityTheory».«RgBcC».«Cxa».«hasDerivAt_entry'» := P2M_PositivityTheory_RgBcC_Cxa_hasDerivAt_entry__2aba517c7eb4
