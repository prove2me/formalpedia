-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:45:35.428569+00:00
-- url     : https://prove2.me/submissions/c7372b84-672e-4a79-ba77-502dfd73fd91

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Theorems.hex_e5.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_res
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res
import Theorems.hex_74.hex_34.Thm_GroundTheory_Arith_SchemeCoh_IsBaseChangeAt_span_range
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b9.hex_38.Thm_GroundTheory_Arith_SchemeCoh_sectionLinearAt_apply
import Theorems.hex_85.hex_c9.Thm_P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.sectionLinearAt_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
variable (hF : IsCoherent F) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution
    (y : Γ((Scheme.Modules.pullback (reesPr I X)).obj F, reesPr I X ⁻¹ᵁ V)) (n : ℕ) :
    (theta₁ hF hV' (resF _ (Scheme.Hom.preimage_mono _ hle) y)).coeff n =
      resF F hle ((theta₁ hF hV y).coeff n) := by
  have hy : y ∈ Submodule.span Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V)
      (Set.range (unitPr I F V)) := by
    rw [(isBaseChangeAt_reesPr (I := I) hF hV).span_range]
    trivial
  induction hy using Submodule.span_induction generalizing n with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    have hres : resF _ (Scheme.Hom.preimage_mono _ hle) (unitPr I F V m) =
        unitPr I F V' (resF F hle m) :=
      (Etale.pullbackUnitApp_res (reesPr I X) F (homOfLE hle) m).symm
    rw [hres, theta₁_unitPr, theta₁_unitPr, PolynomialModule.coeff_single,
      PolynomialModule.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  | zero => simp
  | add z z' _ _ hz hz' =>
    simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hz, hz']
  | smul s z _ hz =>
    rw [Scheme.Modules.map_smul, theta₁_smul, theta₁_smul, reesRingHom_res hle hV hV',
      PolynomialModule.smul_apply, PolynomialModule.smul_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_map, hz, resF_smul]
end GroundTheory.Arith.SchemeCoh
