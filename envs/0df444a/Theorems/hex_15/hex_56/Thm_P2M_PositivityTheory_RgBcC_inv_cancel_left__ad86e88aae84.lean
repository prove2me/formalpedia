-- Prove2me | Theorems.hex_15.hex_56.Thm_P2M_PositivityTheory_RgBcC_inv_cancel_left__ad86e88aae84
-- name    : P2M_PositivityTheory_RgBcC_inv_cancel_left__ad86e88aae84
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:23.928314+00:00
-- url     : https://prove2.me/theorems/1556596b-beb3-5b0a-9ffd-d483e0506403
-- title:
--   P2 M Positivity Theory Rg Bc C inv cancel left  ad86e88aae84: P2 M Positivity Theory Rg Bc C inv cancel left  ad86e88aae84
-- statement:
--   The P2 M Positivity Theory Rg Bc C inv cancel left  ad86e88aae84 construction uses the P2 M Positivity Theory Rg Bc C inv cancel left  ad86e88aae84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L35-L36

import Definitions.hex_8c.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrameZeroApply
import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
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
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
local notation "𝟙W" => (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)
local notation "𝟙Λ" => (1 : Matrix (Finset (Md n)) (Finset (Md n)) ℂ)

theorem P2M_PositivityTheory_RgBcC_inv_cancel_left__ad86e88aae84 {x : Mat n} (hx : x ∈ GLs n) : x⁻¹ * x = 1 := by sorry

alias «PositivityTheory».«RgBcC».«inv_cancel_left'» := P2M_PositivityTheory_RgBcC_inv_cancel_left__ad86e88aae84
