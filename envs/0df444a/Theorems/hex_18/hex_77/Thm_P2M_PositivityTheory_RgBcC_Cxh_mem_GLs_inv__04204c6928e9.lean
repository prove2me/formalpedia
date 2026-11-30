-- Prove2me | Theorems.hex_18.hex_77.Thm_P2M_PositivityTheory_RgBcC_Cxh_mem_GLs_inv__04204c6928e9
-- name    : P2M_PositivityTheory_RgBcC_Cxh_mem_GLs_inv__04204c6928e9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:17.542133+00:00
-- url     : https://prove2.me/theorems/18775a26-1d51-5326-88d0-3224e16ffe05
-- title:
--   P2 M Positivity Theory Rg Bc C Cxh mem GLs inv  04204c6928e9: P2 M Positivity Theory Rg Bc C Cxh mem GLs inv  04204c6928e9
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxh mem GLs inv  04204c6928e9 construction uses the P2 M Positivity Theory Rg Bc C Cxh mem GLs inv  04204c6928e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/FrameInvMulSymZero.lean#L49-L52

import Definitions.hex_fd.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
import Definitions.hex_ff.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnChartInv
import Definitions.hex_34.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_KroneckerSmoothness_FrameInvMulSymZero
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
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxh
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {lam : Fin n → ℤ}

theorem P2M_PositivityTheory_RgBcC_Cxh_mem_GLs_inv__04204c6928e9 {x : Mat n} (hx : x ∈ GLs n) : x⁻¹ ∈ GLs n := by sorry

alias «PositivityTheory».«RgBcC».«Cxh».«mem_GLs_inv'» := P2M_PositivityTheory_RgBcC_Cxh_mem_GLs_inv__04204c6928e9
