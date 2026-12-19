-- Prove2me | Theorems.hex_14.hex_48.Thm_GlobalTheory_T_proper_pullback_system_quasicoherent
-- name    : GlobalTheory.T.proper_pullback_system_quasicoherent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:31.279024+00:00
-- url     : https://prove2.me/theorems/1448895c-e04e-5e34-b978-7df10ed77182
-- title:
--   T: proper pullback system quasicoherent
-- statement:
--   The T construction uses the proper pullback system quasicoherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPullbackSystemQuasicoherentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPullbackSystemQuasicoherentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherent
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_f9.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_pullback_system_quasicoherent : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] (φ : Z ⟶ X), IsProper φ → φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → ∀ (B : Subobject ((Scheme.Modules.pullback φ).obj E)), (B : Z.Modules).IsQuasicoherent → (∀ e, B ⊔ powSub I _ (e + 1) = pullSys I φ E S e) → ∃ c : ℕ, ∀ e, S (e + c) ≤ adjKer φ B ⊔ powSub I E (e + 1) := by sorry
