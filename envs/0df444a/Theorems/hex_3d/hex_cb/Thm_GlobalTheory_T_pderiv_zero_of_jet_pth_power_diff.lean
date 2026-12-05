-- Prove2me | Theorems.hex_3d.hex_cb.Thm_GlobalTheory_T_pderiv_zero_of_jet_pth_power_diff
-- name    : GlobalTheory.T.pderiv_zero_of_jet_pth_power_diff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:37:39.365174+00:00
-- url     : https://prove2.me/theorems/3dcb30d4-fd1f-566a-9da0-53a457c60c5a
-- title:
--   T: pderiv zero of jet pth power diff
-- statement:
--   The T construction uses the pderiv zero of jet pth power diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PderivZeroOfJetPthPowerDiffStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PderivZeroOfJetPthPowerDiffStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PderivZeroOfJetPthPowerDiff
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PderivZeroOfJetPthPowerDiffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pderiv_zero_of_jet_pth_power_diff : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (d : ℕ) (F f : MvPowerSeries (Fin 1 × Fin d) k), (∀ q, MvPowerSeries.pderiv k q f = 0) → (∀ m, ∃ v : Jet k (Fin 1 × Fin d) m, psJet m F = v ^ p - psJet m f) → ∀ q, MvPowerSeries.pderiv k q F = 0 := by sorry
