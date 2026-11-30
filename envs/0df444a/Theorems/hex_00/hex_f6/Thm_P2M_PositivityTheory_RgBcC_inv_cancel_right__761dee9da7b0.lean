-- Prove2me | Theorems.hex_00.hex_f6.Thm_P2M_PositivityTheory_RgBcC_inv_cancel_right__761dee9da7b0
-- name    : P2M_PositivityTheory_RgBcC_inv_cancel_right__761dee9da7b0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:25.830379+00:00
-- url     : https://prove2.me/theorems/00f64137-d82e-5ad4-b580-2625d3ed54a2
-- title:
--   P2 M Positivity Theory Rg Bc C inv cancel right  761dee9da7b0: P2 M Positivity Theory Rg Bc C inv cancel right  761dee9da7b0
-- statement:
--   The P2 M Positivity Theory Rg Bc C inv cancel right  761dee9da7b0 construction uses the P2 M Positivity Theory Rg Bc C inv cancel right  761dee9da7b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InvCancelRight.lean#L38-L39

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

theorem P2M_PositivityTheory_RgBcC_inv_cancel_right__761dee9da7b0 {x : Mat n} (hx : x ∈ GLs n) : x * x⁻¹ = 1 := by sorry

alias «PositivityTheory».«RgBcC».«inv_cancel_right'» := P2M_PositivityTheory_RgBcC_inv_cancel_right__761dee9da7b0
