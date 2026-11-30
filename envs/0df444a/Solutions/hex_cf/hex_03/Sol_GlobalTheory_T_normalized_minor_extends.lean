-- Prove2me | solution 1 for GlobalTheory.T.normalized_minor_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:03.891524+00:00
-- url     : https://prove2.me/submissions/6267dbab-e6d5-4f78-9ff1-97efebd3d387

import Mathlib
import Definitions.hex_d6.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtends
import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_c3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtendsStatement
import Theorems.hex_02.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_normAt_exchange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] (O : Subring F) [IsLocalRing O] {n r : ℕ} (Y : Matrix (Fin n) (Fin r) F) (k : ℕ) (hk : k + 1 ≤ r) (I' : Fin (k + 1) → Fin n) (I : Fin k → Fin n), NormAt O Y (k + 1) hk I' → NormAt O Y k (Nat.le_of_succ_le hk) I → ∃ f : Fin k → Fin (k + 1), Function.Injective f ∧ NormAt O Y k (Nat.le_of_succ_le hk) (I' ∘ f) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.normAt_exchange | exact GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.normAt_exchange | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.normAt_exchange <;> assumption)
end _root_.GlobalTheory.T
