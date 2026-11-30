-- Prove2me | Theorems.hex_22.hex_50.Thm_GlobalTheory_CompanionTheory_CassPush_exists_fixed_proj_eq_piN_pow
-- name    : GlobalTheory.CompanionTheory.CassPush.exists_fixed_proj_eq_piN_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:05:01.225317+00:00
-- url     : https://prove2.me/theorems/2250ce7f-2683-5d78-aad8-b0cf894c5905
-- title:
--   Cass Push: exists fixed proj eq pi N pow
-- statement:
--   The Cass Push construction uses the exists fixed proj eq pi N pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominant.lean#L114-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominant.lean#L114-L192

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_9c.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetRepsStatement
import Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CassPush

theorem GlobalTheory.CompanionTheory.CassPush.exists_fixed_proj_eq_piN_pow : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : PositivityTheory.SphericalProduct.CassData G), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ t : D.T, D.IsStrDom t → ∀ w ∈ fixed (D.piN π) D.JT, ∃ j : ℕ, ∃ v : fixed π D.J, D.proj π (v : V) = D.piN π (t ^ j) w := by sorry
