-- Prove2me | Theorems.hex_06.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_PB_PlVanish_minor_one_same
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PlVanish.minor_one_same
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:51.891427+00:00
-- url     : https://prove2.me/theorems/067cc47b-8829-5ecc-967b-1bdcdfd30a6b
-- title:
--   Pl Vanish: minor one same
-- statement:
--   The Pl Vanish construction uses the minor one same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProportionalMinorsBlockTriangular.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProportionalMinorsBlockTriangular.lean#L43-L46

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_29.hex_2c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinorDeterminants
import Definitions.hex_76.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalMinorsBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PlVanish

theorem GlobalTheory.CompanionTheory.Ar.PB.PlVanish.minor_one_same {N : ℕ} (I : Finset (Fin N)) :
    minorIJ (1 : Matrix (Fin N) (Fin N) ℂ) I I = 1 := by sorry
