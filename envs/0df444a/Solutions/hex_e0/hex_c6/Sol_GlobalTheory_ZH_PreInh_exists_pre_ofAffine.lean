-- Prove2me | solution 1 for GlobalTheory.ZH.PreInh.exists_pre_ofAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:51:17.629616+00:00
-- url     : https://prove2.me/submissions/ae2853b1-c105-4ef5-bd65-e1322d4a342d

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Theorems.hex_26.hex_20.Thm_GlobalTheory_ZH_PreInh_TT_ofAffine
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_ZH_PreModel_pre_sec
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreInh
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.ZH.PreInh
theorem _root_.solution :
    Laws → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) [Algebra.FiniteType o S.R] [IsFractionRing S.R Ω], ∃ Q : ZHPre ρ (RatModel.ofAffine o Ω S.R) ⊤, Q.G = ρ.P.A ∧ Q.Sec ∧ ((∀ x, S.th x ≠ 0 → (S.th x)⁻¹ ∈ S.R) → Q.Ab) := by
  intro hL o Ω _ _ _ hB S ρ _ _
  have : Algebra.FiniteType ℤ o := hB.ft
  have : IsNoetherianRing o := Algebra.FiniteType.isNoetherianRing ℤ o
  have : IsNoetherianRing S.R := Algebra.FiniteType.isNoetherianRing o S.R
  obtain ⟨c⟩ := (hL.cube (Sp S.R) ρ.P ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩ rfl).1
  obtain ⟨h1, h2, h3⟩ := PreModel.pre_sec ρ c
  refine ⟨PreModel.pre ρ c, rfl, h1, fun hu => ⟨h2.trans ?_, fun W _ => h3 W⟩⟩
  exact (Set.eq_univ_of_forall fun z => TT_ofAffine S hu z).symm
end GlobalTheory.ZH.PreInh
