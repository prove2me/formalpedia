-- Prove2me | Theorems.hex_43.hex_88.Thm_GlobalTheory_CompanionTheory_HolOm_fderiv_dir_eq
-- name    : GlobalTheory.CompanionTheory.HolOm.fderiv_dir_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:58:45.786971+00:00
-- url     : https://prove2.me/theorems/4388cea3-60e4-5ce7-928b-72d5145f5858
-- title:
--   Hol Om: fderiv dir eq
-- statement:
--   The Hol Om construction uses the fderiv dir eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L259-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L259-L264

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem GlobalTheory.CompanionTheory.HolOm.fderiv_dir_eq {F : Matrix (Fin n) (Fin n) ℂ → ℂ} {z v : Matrix (Fin n) (Fin n) ℂ}
    {g : ℂ → ℂ} {c : ℂ} (hF : DifferentiableAt ℂ F z) (hg : HasDerivAt g c 0)
    (he : ∀ᶠ s in nhds (0 : ℂ), F (z + s • v) = g s) : fderiv ℂ F z v = c := by sorry
