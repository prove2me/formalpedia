-- Prove2me | solution 1 for GlobalTheory.T.chern_integral_weight_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:08:47.29685+00:00
-- url     : https://prove2.me/submissions/3ab08cc3-92ee-4d3c-b55e-00b50c966797

import Mathlib
import Definitions.hex_0b.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralWeightIndep
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_22.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralWeightIndepStatement
import Theorems.hex_75.hex_e1.Thm_GlobalTheory_CompanionTheory_ChernMass_chernInt_eq_of_isCInf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Var ℂ) (L : LB Y.X) (φ ψ : Weight Y.str (RingHom.id ℂ) L), φ.IsCInf → ψ.IsCInf → φ.chernInt Y.dim Set.univ (fun _ => 1) = ψ.chernInt Y.dim Set.univ (fun _ => 1) := by
  first | exact @GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_isCInf | exact GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_isCInf | (intros; apply GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_isCInf <;> assumption)
end _root_.GlobalTheory.T
