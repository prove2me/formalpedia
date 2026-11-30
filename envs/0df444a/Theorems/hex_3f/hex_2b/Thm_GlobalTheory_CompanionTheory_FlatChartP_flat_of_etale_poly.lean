-- Prove2me | Theorems.hex_3f.hex_2b.Thm_GlobalTheory_CompanionTheory_FlatChartP_flat_of_etale_poly
-- name    : GlobalTheory.CompanionTheory.FlatChartP.flat_of_etale_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:23.695898+00:00
-- url     : https://prove2.me/theorems/3f2b0094-dec6-59a3-80ac-aa030d05b92f
-- title:
--   Flat Chart P: flat of etale poly
-- statement:
--   The Flat Chart P construction uses the flat of etale poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatOfEtalePoly.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatOfEtalePoly.lean#L18-L27

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatChartP
open GlobalTheory.CompanionTheory.ChartAlg

theorem GlobalTheory.CompanionTheory.FlatChartP.flat_of_etale_poly {R D : Type} [CommRing R] [CommRing D] (i : R →+* D) {d : ℕ} (t : Fin d → D)
    (h : (MvPolynomial.eval₂Hom i t : MvPolynomial (Fin d) R →+* D).Etale) : i.Flat := by sorry
