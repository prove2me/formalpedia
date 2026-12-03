-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_algHom_ratios_0ee073aeee11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:51:04.580661+00:00
-- url     : https://prove2.me/submissions/0becbbbb-f9db-484a-b7bb-67fbd015df8a

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_8e.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b
import Theorems.hex_c3.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
    (a : Fin (D + 1)) (ζ : Fin (D + 1) → ℂ) (hζ : ζ a ≠ 0) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun k => l k / l a) →ₐ[ℚ] ℂ,
      ∀ (k : Fin (D + 1)) (hk : l k / l a ∈ Algebra.adjoin ℚ (Set.range fun k => l k / l a)),
        φ ⟨l k / l a, hk⟩ = ζ k / ζ a := by
  obtain ⟨e, he⟩ := exists_ratio_equiv hgen a
  refine ⟨(aeval fun k : {k // k ≠ a} => ζ k.1 / ζ a).comp e.symm.toAlgHom, fun k hk => ?_⟩
  by_cases hka : k = a
  · subst hka
    have h1 : (⟨l k / l k, hk⟩ : Algebra.adjoin ℚ (Set.range fun k' => l k' / l k)) = 1 :=
      Subtype.ext (div_self (ne_zero_of_generic hgen k))
    rw [h1, map_one, div_self hζ]
  · have h1 : (⟨l k / l a, hk⟩ : Algebra.adjoin ℚ (Set.range fun k => l k / l a)) = e (X ⟨k, hka⟩) :=
      Subtype.ext (he ⟨k, hka⟩).symm
    rw [h1]
    simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
