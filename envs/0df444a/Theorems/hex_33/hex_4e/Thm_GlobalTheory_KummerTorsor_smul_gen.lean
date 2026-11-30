-- Prove2me | Theorems.hex_33.hex_4e.Thm_GlobalTheory_KummerTorsor_smul_gen
-- name    : GlobalTheory.KummerTorsor.smul_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:36.355122+00:00
-- url     : https://prove2.me/theorems/334eaf1a-b734-42a1-9fef-0ae0bc166c5c
-- title:
--   Kummer Torsor: smul gen
-- statement:
--   The Kummer Torsor construction uses the smul gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L18-L22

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

theorem GlobalTheory.KummerTorsor.smul_gen (e f : L) :
    (φ fun _ => f) • gen φ e = φ (Fin.cons e (fun _ => f) : Fin (n + 1) → L) • gen φ f := by sorry
