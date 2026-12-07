-- Prove2me | Theorems.hex_3e.hex_9d.Thm_GlobalTheory_CompanionTheory_LFFour_three_column_zero_mem_ball
-- name    : GlobalTheory.CompanionTheory.LFFour.three_column_zero_mem_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:44.253483+00:00
-- url     : https://prove2.me/theorems/3e9db59c-512a-532a-a84f-70a57bcd453e
-- title:
--   LFFour: three column zero mem ball
-- statement:
--   The LFFour construction uses the three column zero mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFourierTransformIdentity.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFourierTransformIdentity.lean#L127-L132

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
import Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFFour
open Ad3 Ad3.LFS Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFFour.three_column_zero_mem_ball {N : ℤ} (e : Fin 2 → F) (he : ∀ a, e a ∈ valBall F N) (a : Fin 2) (b : Fin 3) :
    col3 (0 : Matrix (Fin 2) (Fin 2) F) e a b ∈ valBall F N := by sorry
