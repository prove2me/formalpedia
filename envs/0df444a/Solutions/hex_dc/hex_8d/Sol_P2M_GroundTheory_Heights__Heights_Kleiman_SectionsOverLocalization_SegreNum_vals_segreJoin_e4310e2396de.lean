-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:53.86724+00:00
-- url     : https://prove2.me/submissions/67a0ffe7-f035-49ab-8186-b0c04732d874

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_0d.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_single_3ae8232801f3
import Theorems.hex_ac.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_eq_prod_86834a912bed
import Theorems.hex_22.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_prod_span_blocks_29bc4fe81a32
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution (y : (Σ k, ι k) → Ω) (m₀ : ℕ) (m : K → ℕ) :
    vals F (segreJoin y) (Sum.elim (fun _ => m₀) m) = vals F y (fun k => m k + m₀) := by
  have hS : ∀ u : Unit, vals F (segreJoin y) (Pi.single (Sum.inl u) 1) = ∏ k, vals F y (Pi.single k 1) := by
    intro u
    rw [vals_single]
    simp_rw [vals_single]
    rw [prod_span_blocks]
    rfl
  have hL : ∀ k, vals F (segreJoin y) (Pi.single (Sum.inr k) 1) = vals F y (Pi.single k 1) := by
    intro k
    rw [vals_single, vals_single]
    rfl
  rw [vals_eq_prod, vals_eq_prod, Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [Sum.elim_inl, Sum.elim_inr, hS, hL, pow_add, Finset.prod_mul_distrib, Finset.prod_pow]
  ring
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
