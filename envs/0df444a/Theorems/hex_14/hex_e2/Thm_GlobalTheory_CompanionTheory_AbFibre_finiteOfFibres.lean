-- Prove2me | Theorems.hex_14.hex_e2.Thm_GlobalTheory_CompanionTheory_AbFibre_finiteOfFibres
-- name    : GlobalTheory.CompanionTheory.AbFibre.finiteOfFibres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:20:23.962639+00:00
-- url     : https://prove2.me/theorems/14e2fd4e-6f09-5fde-b469-2ebfdde0350e
-- title:
--   Ab Fibre: finite Of Fibres
-- statement:
--   The Ab Fibre construction uses the finite Of Fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteOfFiniteFibres.lean#L41-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteOfFiniteFibres.lean#L41-L79

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_38.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfFiniteFibres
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbFibre

theorem GlobalTheory.CompanionTheory.AbFibre.finiteOfFibres : PositivityTheory.Tls2.Zar3.Ch1.FiniteOfFibres := by sorry
