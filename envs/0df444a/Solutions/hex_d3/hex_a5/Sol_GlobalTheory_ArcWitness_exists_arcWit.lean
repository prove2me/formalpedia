-- Prove2me | solution 1 for GlobalTheory.ArcWitness.exists_arcWit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:53:31.080787+00:00
-- url     : https://prove2.me/submissions/08886b05-37bf-46d4-b08c-215f500735ed

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_2c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLawsStatement
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_3c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcWitnessModelPoint
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Theorems.hex_9a.hex_1b.Thm_GlobalTheory_ArcWitness_mem_valuationSubring_of_pow_mem
import Theorems.hex_48.hex_ab.Thm_GlobalTheory_PeriodExists_typeFn_period_exist
import Theorems.hex_db.hex_41.Thm_GlobalTheory_T_cmModuli_consequence_of_abelianSchemeLaws
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_T_exists_moduli_scheme_polarized_abelian_level
import Theorems.hex_19.hex_6c.Thm_GlobalTheory_exists_level_goodAt_all_primes_and_idx
import Theorems.hex_16.hex_dc.Thm_GlobalTheory_exists_valuationSubring_complex_prime_mem_nonunits
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open NumberField
end GlobalTheory.HostModel
end
end
section
noncomputable section
namespace GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.HostModel
end
end
section
noncomputable section
namespace GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.HostModel
end
end
section
noncomputable section
namespace GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end GlobalTheory.HostModel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ArcWitness
theorem solution : PartI → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (bF : c.F →+* ℂ) (_ : Algebra (FractionRing ℂ) ℂ) (_ : IsScalarTower ℂ (FractionRing ℂ) ℂ) (a : ArcIn D l (c.V W₀).subtype ℂ (bF.comp (c.V W₀).subtype)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (bF.comp (IntermediateField.inclusion c.le).toRingHom) ty), bF (IntermediateField.inclusion c.le (baseKA l).ρ) = H.rt0 ∧ IsTypeFn H D.p D.q ty ∧ (∃ r z : c.V W₀, (((c.V W₀).subtype r : c.F) : ℂ) = H.rt0 ∧ (((c.V W₀).subtype z : c.F) : ℂ) = zeta l.A) ∧ χ ≫ Y.s = spMap (PowerSeries.C (R := ℂ)) ≫ spMap (bF.comp (c.V W₀).subtype) ∧ (∀ x : Sp (PowerSeries ℂ), PowerSeries.X ∉ x.asIdeal → χ x ∈ Set.range Y.j) ∧ (∀ x : Sp (PowerSeries ℂ), χ x ∈ abLocus Y.t.G ↔ PowerSeries.X ∉ x.asIdeal) ∧ Nontrivial W.P.D.toPre.X ∧ 0 < Fu.n := by
  intro hP
  let H := HostModel.host
  let D := HostModel.hypDatum H
  have hD : 1 ≤ D.p + D.q := by simp [D]
  let Xo : ∀ l : Level H, Moduli D l := fun l => (GlobalTheory.T.exists_moduli_scheme_polarized_abelian_level _ H D l hD).some
  obtain ⟨W₀, hW₀⟩ := GlobalTheory.exists_valuationSubring_complex_prime_mem_nonunits 2 Nat.prime_two
  obtain ⟨l₀, -, -, hi⟩ := GlobalTheory.exists_level_goodAt_all_primes_and_idx _ H 5 (by norm_num)
  obtain ⟨i, -⟩ := hi 2 Nat.prime_two
  obtain ⟨Y, hY, -⟩ := hP.2 _ H D hD Xo
  have h4 := ((hY 2 W₀ Nat.prime_two hW₀).2 i).2.2
  let bF : i.c.F →+* ℂ := i.c.F.val.toRingHom
  let a := restrictArcIn (i.c.V W₀).subtype (HostModel.arcIn i.c ℂ bF)
  obtain ⟨χ, hχ, -⟩ := h4 ℂ _ 1 a (Or.inl ⟨Field.toIsField ℂ, rfl⟩)
  obtain ⟨h1, h2, h3, hA⟩ := (hχ χ).1 rfl
  obtain ⟨W⟩ := (Model.hasArcData_iff _ _ _ _ _ _).1 hA
  obtain ⟨g, ty, hty⟩ := (GlobalTheory.PeriodExists.typeFn_period_exist _ H D).1
  obtain ⟨Fu⟩ := GlobalTheory.T.cmModuli_consequence_of_abelianSchemeLaws _ H D i.l (Xo i.l) (bF.comp (IntermediateField.inclusion i.c.le).toRingHom) g ty hD rfl hty
  haveI : FaithfulSMul ℂ ℂ := inferInstance
  refine ⟨_, _, _, _, H, D, i.l, Xo i.l, i.c, W₀, Y 2 W₀ Nat.prime_two hW₀ i, bF, FractionRing.liftAlgebra ℂ ℂ,
    FractionRing.isScalarTower_liftAlgebra ℂ ℂ, a, χ, W, g, ty, Fu, rfl, hty, ?_, h1, ?_, h2, ?_, Fu.n_pos⟩
  · have hr : H.rt0 ∈ W₀ := mem_valuationSubring_of_pow_mem W₀ two_ne_zero (by
      rw [H.sqrt_neg_disc_sq]
      exact neg_mem (natCast_mem W₀ _))
    have hz : zeta i.l.A ∈ W₀ := mem_valuationSubring_of_pow_mem W₀ i.l.A_pos.ne' (by
      rw [(HostModel.isPrimitiveRoot_zeta i.l.A_pos).pow_eq_one]
      exact one_mem W₀)
    exact ⟨⟨⟨_, HostModel.sqrtNegDisc_mem_coeffField i.c⟩, hr⟩, ⟨⟨_, HostModel.zeta_A_mem_coeff i.c⟩, hz⟩, rfl, rfl⟩
  · intro x hx
    exact h3 x (by rwa [map_one, _root_.one_mul])
  · haveI := a.nontriv
    exact W.e.injective.nontrivial
