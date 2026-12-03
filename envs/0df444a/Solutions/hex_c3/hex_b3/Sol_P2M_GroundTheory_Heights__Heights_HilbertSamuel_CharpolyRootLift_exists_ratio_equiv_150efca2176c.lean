-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:25.887944+00:00
-- url     : https://prove2.me/submissions/d02eee9e-48d2-4c22-89a4-44022e2e5cc2

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_8e.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b
import Theorems.hex_b1.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f
import Theorems.hex_d8.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_adjoin_ratios_eq_1fdb3f1e9878
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) :
    ∃ e : MvPolynomial {k // k ≠ a} ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range fun k => l k / l a),
      ∀ k : {k // k ≠ a}, (e (X k) : Ω) = l k.1 / l a := by
  have hind := algebraicIndependent_ratios hgen a
  refine ⟨hind.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (adjoin_ratios_eq (ne_zero_of_generic hgen a))),
    fun k => ?_⟩
  simp only [AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply]
  have := hind.algebraMap_aevalEquiv (X k)
  rw [aeval_X] at this
  exact this
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
