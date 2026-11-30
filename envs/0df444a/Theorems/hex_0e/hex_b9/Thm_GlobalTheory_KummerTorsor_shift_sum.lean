-- Prove2me | Theorems.hex_0e.hex_b9.Thm_GlobalTheory_KummerTorsor_shift_sum
-- name    : GlobalTheory.KummerTorsor.shift_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:22.686322+00:00
-- url     : https://prove2.me/theorems/0eb95b19-4a11-4e77-8870-170b26b887a1
-- title:
--   Kummer Torsor: shift sum
-- statement:
--   The Kummer Torsor construction uses the shift sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L126-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L126-L138

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem GlobalTheory.KummerTorsor.shift_sum {M : Type} [AddCommGroup M] [Module B M] (v w : B) (hvw : w * v = 1)
    (hw : w ^ (n + 1) = 1) (A : ℕ → M) (hA : A (n + 1) = A 0) :
    ∑ j ∈ Finset.range (n + 1), w ^ j • A (j + 1) =
      ∑ j ∈ Finset.range (n + 1), (w ^ j * v) • A j := by sorry
