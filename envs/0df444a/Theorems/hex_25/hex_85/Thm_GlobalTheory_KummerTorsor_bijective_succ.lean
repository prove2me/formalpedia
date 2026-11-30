-- Prove2me | Theorems.hex_25.hex_85.Thm_GlobalTheory_KummerTorsor_bijective_succ
-- name    : GlobalTheory.KummerTorsor.bijective_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:04.719216+00:00
-- url     : https://prove2.me/theorems/25855f0e-17ea-579b-a3df-fc099de8aff8
-- title:
--   Kummer Torsor: bijective succ
-- statement:
--   The Kummer Torsor construction uses the bijective succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L257-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L257-L311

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

theorem GlobalTheory.KummerTorsor.bijective_succ (hq : IsUnit ((n + 1 : ℕ) : B))
    (hφ : ∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) (ζ : B) (hζ : ζ ^ (n + 1) = 1)
    (hk : ∀ k : ℕ, 0 < k → k < n + 1 → IsUnit (1 - ζ ^ k)) :
    Function.Bijective (Algebra.TensorProduct.productMap
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ) (fun _ => AlgHom.id B (Alg φ)))
      (Pi.algHom B (fun _ : Multiplicative (ZMod (n + 1)) => Alg φ)
        (fun g => (act φ ζ hζ g).toAlgHom))) := by sorry
