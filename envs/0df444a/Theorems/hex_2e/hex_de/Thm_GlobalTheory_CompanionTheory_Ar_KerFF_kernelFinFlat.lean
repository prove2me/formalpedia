-- Prove2me | Theorems.hex_2e.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_KerFF_kernelFinFlat
-- name    : GlobalTheory.CompanionTheory.Ar.KerFF.kernelFinFlat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:35:05.88993+00:00
-- url     : https://prove2.me/theorems/2ede171f-95f3-5dcf-8cda-03a0296bb066
-- title:
--   Ker FF: kernel Fin Flat
-- statement:
--   The Ker FF construction uses the kernel Fin Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlat.lean#L50-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlat.lean#L50-L121

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasChartsOfForallIsAffineOpen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlat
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open GlobalTheory.CompanionTheory.Ar.GR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.KerFF
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.KerFF.kernelFinFlat : PositivityTheory.Tls2.Zar3.Ch1.KernelFinFlat := by sorry
