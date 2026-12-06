-- Prove2me | Theorems.hex_11.hex_cf.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pullSys
-- name    : GlobalTheory.CompanionTheory.GE.closedSys_pullSys
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:57:51.684679+00:00
-- url     : https://prove2.me/theorems/11cf006b-5f4b-5cf9-a6ef-612db6c7519f
-- title:
--   GE: closed Sys pull Sys
-- statement:
--   The GE construction uses the closed Sys pull Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L121-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L121-L171

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

theorem GlobalTheory.CompanionTheory.GE.closedSys_pullSys {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))]
    [IsLocallyNoetherian X] (φ : Z ⟶ X) (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)))
    {E : X.Modules} (hE : IsCoherent E) {S : ℕ → Subobject E} (hS : ClosedSys I E S) :
    ClosedSys I ((Scheme.Modules.pullback φ).obj E) (pullSys I φ E S) := by sorry
