-- Prove2me | Theorems.hex_12.hex_cb.Thm_GlobalTheory_CompanionTheory_GE_PullSupp_supportedIn_pullback
-- name    : GlobalTheory.CompanionTheory.GE.PullSupp.supportedIn_pullback
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:26.097368+00:00
-- url     : https://prove2.me/theorems/12cbcb30-046f-548f-878f-07f3c7e02283
-- title:
--   Pull Supp: supported In pullback
-- statement:
--   The Pull Supp construction uses the supported In pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperSupportPullbackSystem.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperSupportPullbackSystem.lean#L12-L32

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

theorem GlobalTheory.CompanionTheory.GE.PullSupp.supportedIn_pullback {X Z : Scheme.{0}} (φ : Z ⟶ X) {C : X.Modules} {T₀ : Set X}
    (hT : IsClosed T₀) (h : Scheme.Modules.SupportedIn C T₀) :
    Scheme.Modules.SupportedIn ((Scheme.Modules.pullback φ).obj C) (φ.base ⁻¹' T₀) := by sorry
