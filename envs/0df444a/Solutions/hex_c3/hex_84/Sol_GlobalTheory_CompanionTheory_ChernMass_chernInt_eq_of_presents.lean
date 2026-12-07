-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_presents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:41:01.358636+00:00
-- url     : https://prove2.me/submissions/b8f855a4-7e87-46f2-a0eb-9fcba22a0383

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_22.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralWeightIndepStatement
import Definitions.hex_2a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransferStatement
import Definitions.hex_4b.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationIndep
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3e.hex_82.Thm_GlobalTheory_T_chern_integral_presentation_transfer
import Theorems.hex_ef.hex_b2.Thm_GlobalTheory_T_chern_integral_weight_indep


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernMass
namespace GlobalTheory.CompanionTheory.ChernMass
theorem _root_.solution (Y : Var ℂ) (Δ : Y.Dv) (L L' : LB Y.X) (r : L.ι → Y.Fnˣ)
    (r' : L'.ι → Y.Fnˣ) (hL : Presents Δ L r) (hL' : Presents Δ L' r')
    (φ : Weight Y.str (RingHom.id ℂ) L) (ψ : Weight Y.str (RingHom.id ℂ) L')
    (hφ : φ.IsCInf) (hψ : ψ.IsCInf) :
    φ.chernInt Y.dim Set.univ (fun _ => 1) = ψ.chernInt Y.dim Set.univ (fun _ => 1) := by
  obtain ⟨ψ₀, hψ₀, hmass⟩ := GlobalTheory.T.chern_integral_presentation_transfer Y Δ L L' r r' hL hL' φ hφ
  rw [← hmass]
  exact GlobalTheory.T.chern_integral_weight_indep Y L' ψ₀ ψ hψ₀ hψ
end GlobalTheory.CompanionTheory.ChernMass
