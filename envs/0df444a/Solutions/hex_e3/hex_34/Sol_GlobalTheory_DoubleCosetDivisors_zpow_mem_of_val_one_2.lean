-- Prove2me | solution 2 for GlobalTheory.DoubleCosetDivisors.zpow_mem_of_val_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:45:12.210965+00:00
-- url     : https://prove2.me/submissions/d08df276-a4e6-49bc-82f8-f28d8b5b1812

import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_a0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DoubleCosetDivisors
open Matrix
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {O : Subring L}
    (hO : ∀ x : L, (Valued.v : L → WithZero (Multiplicative ℤ)) x ≤ 1 → x ∈ O)
    {u : L} (hu : (Valued.v : L → WithZero (Multiplicative ℤ)) u = 1) (k : ℤ) : u ^ k ∈ O := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
