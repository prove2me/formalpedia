-- Prove2me | Theorems.hex_31.hex_59.Thm_GlobalTheory_CompanionTheory_GE_PushCoh_isCoherent_pushforward_of_isProper
-- name    : GlobalTheory.CompanionTheory.GE.PushCoh.isCoherent_pushforward_of_isProper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:08:01.32686+00:00
-- url     : https://prove2.me/theorems/315950a9-e00f-57cf-8115-9fdc9f1f970d
-- title:
--   Push Coh: is Coherent pushforward of is Proper
-- statement:
--   The Push Coh construction uses the is Coherent pushforward of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPushforwardCoherent.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPushforwardCoherent.lean#L62-L73

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_c1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherent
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
open TopologicalSpace Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PushCoh
attribute [local instance] algebraOfOver

theorem GlobalTheory.CompanionTheory.GE.PushCoh.isCoherent_pushforward_of_isProper {X Z : Scheme.{0}} [IsLocallyNoetherian X] (φ : Z ⟶ X)
    (hφ : IsProper φ) {G : Z.Modules} (hG : IsCoherent G) :
    IsCoherent ((Scheme.Modules.pushforward φ).obj G) := by sorry
