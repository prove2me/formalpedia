-- Prove2me | solution 1 for PositivityTheory.Xgn.A_s_pullback.vertEval_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:33:23.99548+00:00
-- url     : https://prove2.me/submissions/75b8549f-6351-4f98-8643-811e8f0e5da2

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Definitions.hex_50.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiProjectivePrimeIntersectionStatement
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
import Theorems.hex_97.hex_22.Thm_PositivityTheory_Xgn_A_s_pullback_joinCoords_eq_joinCoord
import Theorems.hex_5d.hex_97.Thm_PositivityTheory_Xgn_A_s_pullback_modelDeg_eq_one
import Theorems.hex_10.hex_07.Thm_GlobalTheory_CompanionTheory_Relay_field_extension_intersection_invariance
import Theorems.hex_40.hex_05.Thm_GlobalTheory_T_field_extension_intersection_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mcIdeal joinCoord bcCoord pullDeg liftVar fnField modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type}
variable [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
namespace PositivityTheory.Xgn.A_s_pullback
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω}
    {d : ℕ} (hy : IsModelOver (pointIdeal O y) d)
    (hj : IsModelOver (pointIdeal O (joinCoords y y')) d)
    (hF : fnField O (joinCoord y y') = fnField O y) {f : MRing ι O} {b : K → ℕ}
    (hf : IsMultiHomog f b) (hfP : f ∉ pointIdeal O y) {l : List (K → ℤ)} (hl : l.length = d) :
    vertEval ϖ (pointIdeal O (joinCoords y y')) (joinForm f) (l.map pullDeg) =
      vertEval ϖ (pointIdeal O y) f l := by
  rw [joinCoords_eq_joinCoord] at hj ⊢
  have h := GlobalTheory.T.field_extension_intersection_invariance O Ω K ι y ϖ hϖ d hy Ω K' ι' y' hj b f hf hfP l hl
  rw [modelDeg_eq_one hF, Nat.cast_one, one_mul] at h
  exact h
end PositivityTheory.Xgn.A_s_pullback
