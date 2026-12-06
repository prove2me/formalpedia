-- Prove2me | Theorems.hex_08.hex_8c.Thm_GlobalTheory_MongeAmperePoly_mInt_add_zsmul_poly
-- name    : GlobalTheory.MongeAmperePoly.mInt_add_zsmul_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:02:44.156486+00:00
-- url     : https://prove2.me/theorems/088cfda9-37dd-5415-a693-ecebd8908d06
-- title:
--   Monge Ampere Poly: m Int add zsmul poly
-- statement:
--   The Monge Ampere Poly construction uses the m Int add zsmul poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMongeAmpereMassAddZsmul.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialMongeAmpereMassAddZsmul.lean#L99-L105

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_43.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMongeAmpereMassAddZsmul
import Theorems.hex_ec.hex_43.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_zsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.MongeAmperePoly
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.MongeAmperePoly.mInt_add_zsmul_poly : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : FinHolAtlas e X) (Φ Ψ : Fin e → LocPot X), (∀ i, IsPotential A (Φ i)) →
    (∀ i, IsPotential A (Ψ i)) → ∃ P : Polynomial ℝ, ∀ m : ℤ,
      mInt A (fun i => Φ i + (Ψ i).zsmul m) (fun _ => 1) = P.eval (m : ℝ) := by sorry
