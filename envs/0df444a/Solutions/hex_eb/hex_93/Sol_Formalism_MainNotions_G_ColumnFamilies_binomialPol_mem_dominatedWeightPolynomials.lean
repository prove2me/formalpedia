-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.binomialPol_mem_dominatedWeightPolynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:44:48.877134+00:00
-- url     : https://prove2.me/submissions/7116e4ff-159a-4d1f-9723-deaf170d7515

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
import Theorems.hex_ff.hex_08.Thm_Formalism_MainNotions_G_ColumnFamilies_torusComponent_mem_dominatedWeightPolynomials
import Theorems.hex_60.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_binomialOperator_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  (Pr : (Fin n → ℤ) → Prop)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hTo : TorusActsThroughWeight) (a : Fin n) (k : ℕ) (y : MvPolynomial (ι × Fin n) R)
    (hy : y ∈ dominatedWeightPolynomials LL S Pr) : binomPol R LL S a k y ∈ dominatedWeightPolynomials LL S Pr := by
  classical
  have : binomPol R LL S a k y = ∑ z ∈ y.support.image (fun m => wtS LL S m a),
      (((Ring.choose z k : ℤ) : R)) • weightEntryComponent LL S a z y := by
    conv_lhs => rw [y.as_sum, map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := y.support) (t := y.support.image (fun m => wtS LL S m a))
        (g := fun m => wtS LL S m a) (fun m hm => Finset.mem_image_of_mem _ hm)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [weightEntryComponent, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [binomialOperator_monomial, (Finset.mem_filter.1 hm).2, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (torusComponent_mem_dominatedWeightPolynomials LL S Pr hTo a z y hy)
end Formalism.MainNotions.G.ColumnFamilies
