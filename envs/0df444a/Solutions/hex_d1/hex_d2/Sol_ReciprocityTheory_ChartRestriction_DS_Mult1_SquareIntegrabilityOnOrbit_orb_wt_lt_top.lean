-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.orb_wt_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:55:55.378743+00:00
-- url     : https://prove2.me/submissions/86825184-c6df-4fc3-b910-a2e0f54557a2

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_gnInt_of
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_74.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_S
import Theorems.hex_0b.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_of_haarOn
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul
import Theorems.hex_39.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_AB_nonneg
import Theorems.hex_dc.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_gnLower_of
import Theorems.hex_db.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_pow_mul_le
import Theorems.hex_1f.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_inv_le
import Theorems.hex_bc.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_nonneg
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stSInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) :
    ∫⁻ x, orbL D wt x * wt x ∂D.μG < ∞ := by
  have hGL := gnLower_of h
  have hA := AB_nonneg k r
  have hK : 0 ≤ ReproducingFormula.KH k r := by unfold ReproducingFormula.KH; positivity
  set IS : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (gN (sP p) ^ (-AB k r)) ∂(D.μW.prod D.μN) with hIS
  have hISlt : IS < ∞ := (stSInt h k r Wp D hD (AB k r) le_rfl).lintegral_lt_top
  have hG : ∫⁻ y : Mt k r, ENNReal.ofReal (gN (Matrix.of y) ^ (-AB k r)) ∂D.μG < ∞ :=
    gnInt_of h k r D.μG (AB k r) D.haarG le_rfl
  have hb : ∀ᵐ y ∂D.μG, orbL D wt y * wt y ≤
      (ENNReal.ofReal (ReproducingFormula.KH k r ^ AB k r) * IS) * ENNReal.ofReal (gN (Matrix.of y) ^ (-AB k r)) := by
    filter_upwards [ae_mem_of_haarOn D.haarG] with y hy
    have h1 : 1 ≤ gN (Matrix.of y : Mat k r) := hGL k r _ hy
    have hN : orbL D wt y ≤ ENNReal.ofReal ((ReproducingFormula.KH k r * gN (Matrix.of y)) ^ AB k r) * IS := by
      rw [hIS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_mem_S D] with p hp
      have hs : sP p ∈ GV k r := gv_mul hp.2.1 hp.1.1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc gN (sP p * Matrix.of y) ^ (-(2 * AB k r)) ≤ gN (sP p * Matrix.of y) ^ (-AB k r) :=
            Real.rpow_le_rpow_of_exponent_le (hGL k r _ (gv_mul hs hy)) (by linarith)
        _ ≤ gN (Matrix.of y : Mat k r)⁻¹ ^ AB k r * gN (sP p) ^ (-AB k r) := pow_mul_le hGL hs hy hA
        _ ≤ (ReproducingFormula.KH k r * gN (Matrix.of y)) ^ AB k r * gN (sP p) ^ (-AB k r) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (bc_gN_nonneg _) (ReproducingFormula.gN_inv_le hy) hA)
              (Real.rpow_nonneg (bc_gN_nonneg _) _)
    have e : (ReproducingFormula.KH k r * gN (Matrix.of y : Mat k r)) ^ AB k r * gN (Matrix.of y : Mat k r) ^ (-(2 * AB k r)) =
        ReproducingFormula.KH k r ^ AB k r * gN (Matrix.of y : Mat k r) ^ (-AB k r) := by
      rw [Real.mul_rpow hK (by linarith), mul_assoc, ← Real.rpow_add (by linarith)]
      congr 2; ring
    calc orbL D wt y * wt y
        ≤ ENNReal.ofReal ((ReproducingFormula.KH k r * gN (Matrix.of y)) ^ AB k r) * IS * wt y := by gcongr
      _ = IS * ENNReal.ofReal ((ReproducingFormula.KH k r * gN (Matrix.of y : Mat k r)) ^ AB k r *
            gN (Matrix.of y : Mat k r) ^ (-(2 * AB k r))) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          unfold wt bcPow; ring
      _ = _ := by rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg hK _)]; ring
  refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hISlt.ne)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hISlt) hG
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
