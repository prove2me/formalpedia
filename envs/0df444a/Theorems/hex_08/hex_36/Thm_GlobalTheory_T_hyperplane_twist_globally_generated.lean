-- Prove2me | Theorems.hex_08.hex_36.Thm_GlobalTheory_T_hyperplane_twist_globally_generated
-- name    : GlobalTheory.T.hyperplane_twist_globally_generated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:06:34.566769+00:00
-- url     : https://prove2.me/theorems/0836d522-8f8d-5638-8ac5-acfb5b404fee
-- title:
--   T: hyperplane twist globally generated
-- statement:
--   The T construction uses the hyperplane twist globally generated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperplaneTwistGloballyGeneratedStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperplaneTwistGloballyGeneratedStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGenerated
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_1c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGeneratedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperplane_twist_globally_generated : ∀ (Y : Var ℂ) (i : Fin (Y.N + 1)) (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart ℂ Y.N i) (Δ : Y.Dv), ∀ᶠ m : ℕ in Filter.atTop, ∃ (L : LB Y.X) (r : L.ι → Y.Fnˣ) (n : ℕ) (b : Fin n → L.Sec), L.IsLB ∧ Presents (Δ + m • Y.hyp hi) L r ∧ ⨆ j, nonzeroLocus (b j) = ⊤ := by sorry
