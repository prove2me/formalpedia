-- Prove2me | solution 1 for GlobalTheory.ZH.ClassWeight.row_weight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:14:08.359302+00:00
-- url     : https://prove2.me/submissions/dd602ffc-efc5-4449-9e50-5d1aadd087ab

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_2f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibreStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibreStatement
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomogeneousCoordinatesOfGeometricFibreStatement
import Definitions.hex_f5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericSectionsFromIntegralModelStatement
import Definitions.hex_da.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinatesStatement
import Definitions.hex_f6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingFormStatement
import Definitions.hex_6b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPointsStatement
import Definitions.hex_15.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisSeparatesStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_2b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricLiftOddOrderActsAsExpansionOperatorStatement
import Definitions.hex_7f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameOfOne
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisRowsHaveClassWeight
import Theorems.hex_0e.hex_67.Thm_GlobalTheory_T_abelianSections_proportional_of_coordinates
import Theorems.hex_5f.hex_72.Thm_GlobalTheory_T_crd_ne_zero_injective_surjective_of_basis
import Theorems.hex_06.hex_3b.Thm_GlobalTheory_T_exists_generic_sections_from_integral_model
import Theorems.hex_06.hex_b0.Thm_GlobalTheory_T_exists_symmetricLift_action_geometricFibre
import Theorems.hex_3e.hex_6c.Thm_GlobalTheory_T_homogeneousCoordinates_of_geometricFibre
import Theorems.hex_d6.hex_76.Thm_GlobalTheory_T_linearIndependent_thetaBasis_geometric_fibre
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_ZH_ClassWeight_act_of_class
import Theorems.hex_af.hex_30.Thm_GlobalTheory_ZH_ClassWeight_exists_moved
import Theorems.hex_0b.hex_dd.Thm_GlobalTheory_ZH_ClassWeight_exists_torus_point
import Theorems.hex_2f.hex_b0.Thm_GlobalTheory_ZH_ClassWeight_kf_bijective
import Theorems.hex_96.hex_f9.Thm_GlobalTheory_ZH_ClassWeight_mulVec_eq_of_eigen
import Theorems.hex_46.hex_4e.Thm_GlobalTheory_ZH_ClassWeight_proj_mulVec
import Theorems.hex_a5.hex_dc.Thm_GlobalTheory_ZH_CrdCalc_crd_calculus
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ClassWeight
open GlobalTheory.UT
theorem solution : GlobalTheory.UT.LL → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (σ : S.J → (u.H S.N).Sec) (cls : S.J → u.D.toPre.X) (f : S.J → ∀ α, u.D.toPre.SecB S.N α), u.Basis l S.N σ cls f → ∀ b : Matrix S.J S.J (FractionRing u.V), u.Link σ b → ∀ i, ((S.proj _ (l.wt (cls i))).map fun a => y₀ (algebraMap o S.R a)).mulVec (b.map (algebraMap _ (PadicAlgCl p)) i) = b.map (algebraMap _ (PadicAlgCl p)) i := by
  intro hL hT o Ω _ _ _ _ S ρ p _ y₀ u l σ cls f hB b hb i
  have : CharZero u.V :=
    ((algebraMap (FractionRing u.V) (PadicAlgCl p)).comp (algebraMap u.V (FractionRing u.V))).charZero
  have hA : AdmBase u.V (IsLocalRing.maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  have hodd : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
  have hN₄ : 4 ≤ S.N := by
    have h₁ : 2 ≤ ρ.n ^ ρ.k := ρ.n_prime.two_le.trans (Nat.le_self_pow (by have := ρ.two_le; omega) _)
    rw [ρ.N_eq]
    exact Nat.pow_le_pow_left h₁ 2
  obtain ⟨w, hw⟩ := u.lb
  obtain ⟨w₀, hw₀⟩ := u.U.toUnifPre.ext
  choose s hs using fun j => exists_moved u hw (ρ.s j)
  obtain ⟨t, e, ht, he, hcrd⟩ := GlobalTheory.T.exists_generic_sections_from_integral_model hL o Ω S ρ p y₀ u S.N S.J σ f hB.2.2.2.1 hB.2.2.2.2.1 w₀ hw₀
  obtain ⟨c, hc⟩ := GlobalTheory.T.abelianSections_proportional_of_coordinates hL.1.globalFns u.V u.A (PadicAlgCl p) S.N S.J S.J t s
    (b.map (algebraMap _ (PadicAlgCl p))) fun z => by
      obtain ⟨a, rfl⟩ : ∃ a : u.PtC, z = a ≫ u.U.gen.hom := ⟨z ≫ u.U.gen.inv, by simp⟩
      obtain ⟨v, hv⟩ := ((CrdCalc.crd_calculus _ (LPow u.A.A u.A.L (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p))) _ s
        (DVR.linComb_isLB _ u.A.isLB _ _)).1 (PadicAlgCl p) (ptSecT u.A.A (a ≫ u.U.gen.hom)).left).1
      have h₁ := hb a v (GlobalTheory.T.homogeneousCoordinates_of_geometricFibre o Ω S ρ p y₀ u w hw s hs a v hv)
      exact ⟨v, (GlobalTheory.T.crd_ne_zero_injective_surjective_of_basis hL o Ω S ρ p y₀ u l S.N hN₄ S.J σ cls f hB).1 a _ h₁, hv, hcrd a _ h₁⟩
  let y : o →+* PadicAlgCl p := y₀.comp (algebraMap o S.R)
  refine proj_mulVec S l.isoFree _ y _ fun a => ?_
  obtain ⟨q, x, τ, hq₀, hτ, hτN, hq, hx, hwt⟩ := exists_torus_point hL hT l a
  obtain ⟨θ, hθ, hact⟩ := GlobalTheory.T.exists_symmetricLift_action_geometricFibre o Ω S ρ p y₀ u w hw s hs a.1 _ hx (hq w₀ hw₀).1
  obtain ⟨E, hE, -⟩ := GlobalTheory.thetaGrp_acts_linearly hL.1.globalFns _ u.A (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p))
  have h₁ : ∀ j, E θ (SecM.ofSec u.A.A (s j)) =
      ∑ m, kf u.V (PadicAlgCl p) (y (S.ρ a m j)) • SecM.ofSec u.A.A (s m) := fun j =>
    hact j (SecM.toSec u.A.A (E θ (SecM.ofSec u.A.A (s j)))) ((hE _ _ _).2 rfl)
  have h₂ : E θ (SecM.ofSec u.A.A (t i)) =
      kf u.V (PadicAlgCl p) (y S.ζN ^ (l.wt (cls i) a).val) • SecM.ofSec u.A.A (t i) := by
    have h₃ := act_of_class hL hA u.semi u.U hodd q hq₀ hτ hτN hq hθ hw₀ (ht i) (cls i)
      (fun α hα => he i α (hB.2.2.2.2.2.1 i α hα)) (t' := SecM.toSec u.A.A (E θ (SecM.ofSec u.A.A (t i))))
      ((hE _ _ _).2 rfl)
    exact h₃.trans (congrArg (fun z => kf u.V (PadicAlgCl p) z • SecM.ofSec u.A.A (t i)) (hwt (cls i)))
  exact mulVec_eq_of_eigen (kf u.V (PadicAlgCl p)) (kf_bijective _ _).1 (E θ).toLinearMap
    (GlobalTheory.T.linearIndependent_thetaBasis_geometric_fibre hL o Ω S ρ p y₀ u w hw s hs) ((S.ρ a).map y) h₁ h₂ (hc i)
