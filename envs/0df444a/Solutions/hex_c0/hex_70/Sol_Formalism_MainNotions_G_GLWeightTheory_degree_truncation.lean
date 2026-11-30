-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.degree_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:58:01.945361+00:00
-- url     : https://prove2.me/submissions/b680b556-a2ec-4141-94b2-cc04c7356de6

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_b3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_le_valS
import Theorems.hex_7e.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_lam1S_le
import Theorems.hex_b5.hex_55.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withTop_le
import Theorems.hex_f6.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withBot_le
import Theorems.hex_5e.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_cov_add_vec_le
import Theorems.hex_00.hex_41.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_mem_val
import Theorems.hex_66.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_mem_lam
import Theorems.hex_d3.hex_96.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_twist_C_mem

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) : DegreeTruncationLemma D := by
  unfold DegreeTruncationLemma
  intro R _ ι _ LL n _ S c T hT q F
  constructor
  · refine flt_withTop_le fun t ht => ?_
    rw [flt_le_valS, _root_.map_sum]
    refine AddSubgroup.sum_mem _ fun m hm => ?_
    rw [MvPolynomial.smul_eq_C_mul, _root_.map_mul]
    have h1 := flt_twist_C_mem LL S (lastIdx n) 1 (q m)
    have h2 := flt_op_mem_val LL S ht m m (4 * c) ((flt_cov_add_vec_le LL S m).trans (hT m hm))
    have h3 := (laurentCoeffFiltration R n _ 1).mul_mem h1 h2
    rwa [zero_add] at h3
  · refine flt_withBot_le fun M hM => ?_
    rw [flt_lam1S_le, _root_.map_sum]
    refine AddSubgroup.sum_mem _ fun m hm => ?_
    rw [MvPolynomial.smul_eq_C_mul, _root_.map_mul]
    have h1 := flt_twist_C_mem LL S (0 : Fin n) (-1) (q m)
    have h2 := flt_op_mem_lam LL S hM m m (4 * c)
      (by have h4 := flt_cov_add_vec_le LL S m; have h5 := hT m hm; omega)
    have h3 := (laurentCoeffFiltration R n _ (-1)).mul_mem h1 h2
    rwa [zero_add] at h3
end Formalism.MainNotions.G.GLWeightTheory
