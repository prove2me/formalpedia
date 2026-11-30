-- Prove2me | solution 1 for GlobalTheory.ZeroCells.ne_one_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:02.887441+00:00
-- url     : https://prove2.me/submissions/d0b7d023-8018-4ea8-9f16-bac4b8b235d1

import Mathlib
import Definitions.hex_fe.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardSpacedDetectedLe
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaZeroDetect
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroCells
namespace GlobalTheory.ZeroCells
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) {χ : DirichletCharacter ℂ (N + 1)}
    (h : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [isPrimitive_def, conductor_one] at h
  omega
end GlobalTheory.ZeroCells
