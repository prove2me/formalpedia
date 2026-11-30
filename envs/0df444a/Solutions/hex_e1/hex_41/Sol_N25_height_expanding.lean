-- Prove2me | solution 1 for N25.height_expanding
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:52:44.615439+00:00
-- url     : https://prove2.me/submissions/95b9e403-c59c-4c93-82f3-97ed06866396

import Mathlib
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_be.hex_fc.Thm_N25_piEnd_mem_M
import Theorems.hex_01.hex_4c.Thm_ModularCurve_galois_smul_genOpH_comm
import Theorems.hex_de.hex_8d.Thm_N25_exists_northcott_boundedDefect_height_on_M
import Definitions.hex_a1.hex_c7.Def_AlgebraicGeometry_SymmetricFiniteFrame
import Theorems.hex_84.hex_b4.Thm_ModularCurve_exists_abelianSchemePropertyBundle_model_jH
import Theorems.hex_63.hex_de.Thm_AlgebraicGeometry_Scheme_exists_specMap_fixedField_comp_eq_of_forall_comp_eq
import Theorems.hex_a5.hex_12.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback
import Definitions.hex_98.hex_95.Def_AlgebraicGeometry_ProjPresentationHeight
import Theorems.hex_f5.hex_1c.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq
import Definitions.hex_f6.hex_95.Def_AlgebraicGeometry_ModulesSectionsTensorV2
import Theorems.hex_65.hex_43.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Definitions.hex_49.hex_81.Def_AlgebraicGeometry_ProjSpacePoints
import Definitions.hex_6b.hex_28.Def_AlgebraicGeometry_ProjSpaceEquivalence
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Theorems.hex_64.hex_f0.Thm_N25_gamma_mem_M
import Definitions.hex_ed.hex_ab.Def_N25_LocalKummerEquivariance
import Theorems.hex_89.hex_dc.Thm_N25_gamma_pow_five
import Theorems.hex_cf.hex_85.Thm_N25_cyclotomic_gamma
import Theorems.hex_e3.hex_20.Thm_N25_Alg_exists_canonicalQuadratic_of_boundedDefects
import Theorems.hex_5c.hex_cc.Thm_N25_Alg_exists_invariant_quadratic_of_pow_five
import Theorems.hex_54.hex_df.Thm_N25_Alg_quadratic_norm71_expansion

set_option autoImplicit false

noncomputable section

namespace N25

/-- Averaging a canonical height over the order-five diamond action gives expansion. -/
theorem _root_.solution :
    ∃ q : ↥N25.M → ℝ, (∀ B : ℝ, {x | q x ≤ B}.Finite) ∧
      ∀ x : ↥N25.M, (7 / 3 : ℝ) * q x ≤ q ⟨N25.piEnd x, N25.piEnd_mem_M x.2⟩ := by
  obtain ⟨h₀, C₂, Cp, hnn, hN, hd, hp⟩ := exists_northcott_boundedDefect_height_on_M
  obtain ⟨q₀, hqnn, hpar, _, hqN⟩ :=
    Alg.exists_canonicalQuadratic_of_boundedDefects h₀ hnn hN C₂ Cp hd hp
  let d : ↥M →+ ↥M :=
    { toFun := fun x => ⟨gamma x, gamma_mem_M x.2⟩
      map_zero' := Subtype.ext gamma.map_zero
      map_add' := fun x y => Subtype.ext (gamma.map_add x y) }
  have hd5 (x : ↥M) : d (d (d (d (d x)))) = x := Subtype.ext (gamma_pow_five x)
  obtain ⟨q, hnn, hpar, hinv, hN⟩ :=
    Alg.exists_invariant_quadratic_of_pow_five d hd5 q₀ hqnn hpar hqN
  refine ⟨q, hN, ?_⟩
  intro x
  have hphi (y : ↥M) : y + d y + d (d y) + d (d (d y)) + d (d (d (d y))) = 0 :=
    Subtype.ext (cyclotomic_gamma y)
  have h := Alg.quadratic_norm71_expansion d hphi q hpar hinv hnn x
  have heq : 2 • x + 4 • d x + d (d x) = ⟨piEnd x, piEnd_mem_M x.2⟩ := by
    apply Subtype.ext
    rfl
  rw [heq] at h
  exact h

end N25
