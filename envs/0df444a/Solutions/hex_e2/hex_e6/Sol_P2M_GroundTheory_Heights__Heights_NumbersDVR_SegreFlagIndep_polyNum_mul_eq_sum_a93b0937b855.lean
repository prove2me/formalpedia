-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:19:33.817022+00:00
-- url     : https://prove2.me/submissions/4a103fc7-666f-4095-8f67-2c09429ffa7c

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
import Theorems.hex_cd.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (e : ℕ)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {N r : ℕ} (d : Fin N → K → ℤ) (Y : Fin r → K → ℤ)
    (A : MvPolynomial (Fin N) ℤ) (R : MvPolynomial (Fin r) ℤ) :
    polyNum I V e (Fin.append d Y) (rename (Fin.castAdd r) A * rename (Fin.natAdd N) R) =
      ∑ ν ∈ R.support, R.coeff ν *
        polyNum I V e (Fin.append d Y) (rename (Fin.castAdd r) A * rename (Fin.natAdd N) (monomial ν 1)) := by
  conv_lhs => rw [as_sum R]
  rw [map_sum, Finset.mul_sum, ← polyNumHom_apply, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have : monomial ν (R.coeff ν) = R.coeff ν • monomial ν (1 : ℤ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_zsmul, mul_smul_comm, map_zsmul, polyNumHom_apply, smul_eq_mul]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
