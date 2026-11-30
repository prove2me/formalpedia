-- Prove2me | solution 1 for PositivityTheory.Xgn.MaximalTorusFibre.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:47.083416+00:00
-- url     : https://prove2.me/submissions/7e5273c6-2927-4f53-a6e1-a315c9bd3a59

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_4d.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MaximalTorusInFibre
import Theorems.hex_2e.hex_47.Thm_PositivityTheory_Xgn_MaximalTorusFibre_pt_inj
import Theorems.hex_b7.hex_77.Thm_PositivityTheory_Xgn_MaximalTorusFibre_pt_surj
import Theorems.hex_65.hex_c7.Thm_PositivityTheory_Xgn_MaximalTorusFibre_pt_eq_spm
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_30.hex_66.Thm_GlobalTheory_TorusToProper_pt_nat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_isUnit_eq_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MaximalTorusFibre
open GlobalTheory.TorusToProper ReciprocityTheory.ChartRestriction.G.Out.GtBCPf ReciprocityTheory.ChartRestriction.G.Out.PullGtPf
variable {K : Type} [Field K] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace PositivityTheory.Xgn.MaximalTorusFibre
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X]
    (w : splitTorus (Sp K) X ⟶ splitTorus (Sp K) Y) (hw : (1 : sp K K ⟶ _) ≫ w = 1) :
    ∃ φ : Y →+ X, ∀ (R : Type) [CommRing R] [Algebra K R] (θ : Multiplicative X →* Rˣ),
      pt K X R θ ≫ w = pt K Y R (θ.comp (AddMonoidHom.toMultiplicative φ)) := by
  classical
  obtain ⟨ψ, hψ⟩ := pt_surj (K := K) (X := Y) (AddMonoidAlgebra K X)
    (pt K X (AddMonoidAlgebra K X) (univ K X) ≫ w)
  have hunit : ∀ y : Y, ∃ (a : X) (c : K), IsUnit c ∧
      ((ψ (Multiplicative.ofAdd y) : (AddMonoidAlgebra K X)ˣ) : AddMonoidAlgebra K X) =
        AddMonoidAlgebra.single a c :=
    fun y => Rosenlicht.isUnit_eq_single (Units.isUnit _)
  choose f c hc hfc using hunit
  let ε : AddMonoidAlgebra K X →ₐ[K] K :=
    AddMonoidAlgebra.lift K K X ((Units.coeHom K).comp (1 : Multiplicative X →* Kˣ))
  have hε1 : (Units.map (ε : AddMonoidAlgebra K X →* K)).comp (univ K X) = 1 :=
    pt_eq_spm (K := K) (X := X) K 1
  have h1 : spm ε ≫ pt K X (AddMonoidAlgebra K X) (univ K X) = 1 := by
    rw [← pt_nat, hε1, map_one]
  have hε : (Units.map (ε : AddMonoidAlgebra K X →* K)).comp ψ = 1 := by
    apply pt_inj (K := K) (X := Y) K
    rw [pt_nat, hψ, ← Category.assoc, h1, map_one]
    exact hw
  have hc1 : ∀ y, c y = 1 := by
    intro y
    have h2 := congrArg (fun g => ((g (Multiplicative.ofAdd y) : Kˣ) : K)) hε
    simpa [ε, hfc, AddMonoidAlgebra.lift_single] using h2
  have hψs : ∀ y, ((ψ (Multiplicative.ofAdd y) : (AddMonoidAlgebra K X)ˣ) : AddMonoidAlgebra K X) =
      AddMonoidAlgebra.single (f y) 1 := fun y => by rw [hfc, hc1]
  have hadd : ∀ y y', f (y + y') = f y + f y' := by
    intro y y'
    have h := congrArg (fun u : (AddMonoidAlgebra K X)ˣ => (u : AddMonoidAlgebra K X))
      (map_mul ψ (Multiplicative.ofAdd y) (Multiplicative.ofAdd y'))
    simp only [Units.val_mul, ← ofAdd_add, hψs, AddMonoidAlgebra.single_mul_single] at h
    rw [show (1 : K) * 1 = 1 from mul_one 1] at h
    exact (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := K))).mp h
  refine ⟨AddMonoidHom.mk' f hadd, ?_⟩
  intro R _ _ θ
  let L : AddMonoidAlgebra K X →ₐ[K] R := AddMonoidAlgebra.lift K R X ((Units.coeHom R).comp θ)
  have hL : (Units.map (L : AddMonoidAlgebra K X →* R)).comp (univ K X) = θ := pt_eq_spm R θ
  have e1 : pt K X R θ = spm L ≫ pt K X (AddMonoidAlgebra K X) (univ K X) := by
    rw [← pt_nat, hL]
  rw [e1, Category.assoc, ← hψ, ← pt_nat]
  congr 1
  ext y
  simp [L, hψs, AddMonoidAlgebra.lift_single]
end PositivityTheory.Xgn.MaximalTorusFibre
