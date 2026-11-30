-- Prove2me | solution 1 for PositivityTheory.Xgn.MultihomogeneousOrbit.orb_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:59:28.823581+00:00
-- url     : https://prove2.me/submissions/b564c274-5107-4c22-be2c-cee3e0bfadae

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8f.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RelevantPrimeOrbitClosure
import Theorems.hex_ab.hex_72.Thm_PositivityTheory_Xgn_MultihomogeneousOrbit_prod_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousOrbit
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace PositivityTheory.Xgn.MultihomogeneousOrbit
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (a : K → ℕ) (s : MvPolynomial (Σ k, ι k) ℤ)
    (hs : s.IsWeightedHomogeneous (blockWeight ι) a) :
    orb z s = C (eval z (MvPolynomial.map (Int.castRingHom ℂ) s)) *
      ∏ k, (X k : MvPolynomial K ℂ) ^ a k := by
  conv_lhs => rw [s.as_sum]
  conv_rhs => rw [s.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hw : Finsupp.weight (blockWeight ι) d = a := hs (mem_support_iff.mp hd)
  simp only [orb, coe_eval₂Hom, eval₂_monomial, map_monomial, eval_monomial, mul_pow,
    Finsupp.prod_mul]
  rw [prod_weight, hw]
  simp [map_finsuppProd, mul_assoc]
end PositivityTheory.Xgn.MultihomogeneousOrbit
