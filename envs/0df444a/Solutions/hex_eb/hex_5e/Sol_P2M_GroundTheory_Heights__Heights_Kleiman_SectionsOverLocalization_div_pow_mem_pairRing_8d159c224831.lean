-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:43.990219+00:00
-- url     : https://prove2.me/submissions/aa442454-f35f-4b5b-a41c-5ef6dd308703

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_ac.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing__33c9c9c51034
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_4e.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_pow_zero_sub_b7a88b6ce0bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) (i : Fin (N + 1)) (k : ℕ) (y : Ω)
    (hy : y ∈ ((Kleiman.pullSys (S := S) x x').pow k).sub (Kleiman.singleChart hi')) :
    y / x i ^ k ∈ pairRing S x' x i' i := by
  have hA := chartRing_le_pairRing' (S := S) (x := x) hi' i
  induction k generalizing y with
  | zero =>
    rw [TranslateEq.pow_zero_sub] at hy
    rw [pow_zero, div_one]
    exact hA hy
  | succ k ih =>
    change y ∈ Submodule.span _ _ at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨q, hq, z', hz', rfl⟩ := hz
      have hq' : q / x i ∈ pairRing S x' x i' i := by
        change q ∈ Submodule.span _ (Set.range x) at hq
        induction hq using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a, rfl⟩ := hz
          exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
        | zero => rw [zero_div]; exact Subalgebra.zero_mem _
        | add u v _ _ hu hv => rw [add_div]; exact Subalgebra.add_mem _ hu hv
        | smul c u _ hu =>
          rw [Kleiman.chartRing_smul_def, mul_div_assoc]
          exact Subalgebra.mul_mem _ (hA c.2) hu
      have e : q • z' / x i ^ (k + 1) = (q / x i) * (z' / x i ^ k) := by
        rw [smul_eq_mul, pow_succ]; ring
      rw [e]
      exact Subalgebra.mul_mem _ hq' (ih z' hz')
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add u v _ _ hu hv => rw [add_div]; exact Subalgebra.add_mem _ hu hv
    | smul c u _ hu =>
      rw [Kleiman.chartRing_smul_def, mul_div_assoc]
      exact Subalgebra.mul_mem _ (hA c.2) hu
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
