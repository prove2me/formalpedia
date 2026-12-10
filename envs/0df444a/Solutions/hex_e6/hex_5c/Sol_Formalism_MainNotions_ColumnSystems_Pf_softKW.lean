-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softKW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:48:22.49198+00:00
-- url     : https://prove2.me/submissions/684d2b09-5b95-4f6b-a242-46dd72a39a1b

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_8e.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_normal_weight_vector_zero_eq_zero
import Theorems.hex_04.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_vecS
import Theorems.hex_75.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_Xpow
import Theorems.hex_3b.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_two_le_pd
import Theorems.hex_75.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_kW_pol
import Theorems.hex_8c.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_kW_inA
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_97.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_of_exact
import Theorems.hex_85.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_X_int
import Theorems.hex_4e.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_mem_Pol
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_ColumnSystems_Pf_key3Ord
import Theorems.hex_be.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_key_lift_identity_lower
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff
import Theorems.hex_85.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_mem_intSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j))
    (c : Fin X.m) : SoftOK S.w (kWkey O X j i c.succ) 1 (sgKW O X j i c) (dgKW X j i) where
  fac := by
    refine IsFac.of_exact (e := X.p ^ (segDists X.TT j).get i - 1)
      (r := -(MvPolynomial.X ((topOdd X j i, true), 0) *
        MvPolynomial.X ((topStart X j, true), c.succ) ^ (X.p ^ (segDists X.TT j).get i))) (kW_inA j i _)
      (fun g hg => (key3Ord X O S hS hD j i g hg).2 c) (two_le_pd hD j i) ?_ ?_ ?_
    · exact (mem_intSub O _).1 (Subalgebra.mul_mem _ (X_int _) (Subalgebra.pow_mem _ (X_int _) _))
    · exact (mem_intSub O _).1 (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (X_int _) (Subalgebra.pow_mem _ (X_int _) _)))
    · rw [key_lift_identity_lower, pow_one, smul_neg, ← sub_eq_add_neg]; rfl
  sgHom := ndHom_iff.2 (by
    have := wh_Xpow (K := KK O) (wN X) ((topOdd X j i, true), c.succ) ((topStart X j, true), 0)
      (X.p ^ (segDists X.TT j).get i)
    rwa [normal_weight_vector_zero_eq_zero, wN_vecS, mul_zero, add_zero] at this)
  liftPol := identity_lift_mem_Pol _ (kW_pol j i _)
  sgPol := mem_Pol_iff.2 fun l => wh_Xpow (wL X l) _ _ _
end Formalism.MainNotions.ColumnSystems.Pf
