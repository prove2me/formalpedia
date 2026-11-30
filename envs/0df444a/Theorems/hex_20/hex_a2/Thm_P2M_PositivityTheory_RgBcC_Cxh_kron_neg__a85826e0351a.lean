-- Prove2me | Theorems.hex_20.hex_a2.Thm_P2M_PositivityTheory_RgBcC_Cxh_kron_neg__a85826e0351a
-- name    : P2M_PositivityTheory_RgBcC_Cxh_kron_neg__a85826e0351a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:43.687219+00:00
-- url     : https://prove2.me/theorems/20a2bb7f-8cc3-5ee7-bad0-e969b483c77a
-- title:
--   P2 M Positivity Theory Rg Bc C Cxh kron neg  a85826e0351a: P2 M Positivity Theory Rg Bc C Cxh kron neg  a85826e0351a
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxh kron neg  a85826e0351a construction uses the P2 M Positivity Theory Rg Bc C Cxh kron neg  a85826e0351a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/SumKronLeft.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/KroneckerSmoothness/SumKronLeft.lean#L31-L32

import Definitions.hex_fd.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigOf
import Definitions.hex_fd.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_KroneckerSmoothness_SumKronLeft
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

theorem P2M_PositivityTheory_RgBcC_Cxh_kron_neg__a85826e0351a {κ μ : Type*} (A : Matrix κ κ ℂ) (B : Matrix μ μ ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by sorry

alias «PositivityTheory».«RgBcC».«Cxh».«kron_neg'» := P2M_PositivityTheory_RgBcC_Cxh_kron_neg__a85826e0351a
