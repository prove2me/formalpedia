-- Prove2me | Theorems.hex_46.hex_b3.Thm_GlobalTheory_CompanionTheory_GE_PullSupp_propSupp_pullSys
-- name    : GlobalTheory.CompanionTheory.GE.PullSupp.propSupp_pullSys
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:24.707632+00:00
-- url     : https://prove2.me/theorems/46b3108f-dcb3-541c-8cfd-2f9d156bb093
-- title:
--   Pull Supp: prop Supp pull Sys
-- statement:
--   The Pull Supp construction uses the prop Supp pull Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperSupportPullbackSystem.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperSupportPullbackSystem.lean#L88-L95

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperSupportPullbackSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PullSupp

theorem GlobalTheory.CompanionTheory.GE.PullSupp.propSupp_pullSys : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}}
    [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] (φ : Z ⟶ X), IsProper φ →
    φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ {E : X.Modules}, IsCoherent E →
    ∀ {S : ℕ → Subobject E}, ClosedSys I E S → PropSupp A (S 0) → PropSupp A (pullSys I φ E S 0) := by sorry
