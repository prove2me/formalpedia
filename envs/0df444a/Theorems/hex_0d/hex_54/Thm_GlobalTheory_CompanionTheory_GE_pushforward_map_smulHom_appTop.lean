-- Prove2me | Theorems.hex_0d.hex_54.Thm_GlobalTheory_CompanionTheory_GE_pushforward_map_smulHom_appTop
-- name    : GlobalTheory.CompanionTheory.GE.pushforward_map_smulHom_appTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:12.64127+00:00
-- url     : https://prove2.me/theorems/0d54f9c2-852e-55f0-bd7e-f1c2cd2a0f8a
-- title:
--   GE: pushforward map smul Hom app Top
-- statement:
--   The GE construction uses the pushforward map smul Hom app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L18-L29

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward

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

theorem GlobalTheory.CompanionTheory.GE.pushforward_map_smulHom_appTop (φ : Z ⟶ X) (H : Z.Modules) (r : Γ(X, ⊤)) :
    (Scheme.Modules.pushforward φ).map (GroundTheory.Arith.SchemeCoh.smulHom H (φ.appTop r)) =
      GroundTheory.Arith.SchemeCoh.smulHom ((Scheme.Modules.pushforward φ).obj H) r := by sorry
