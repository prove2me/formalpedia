-- Prove2me | solution 1 for GlobalTheory.CM.NumInh.exists_isDiffOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:54:29.287147+00:00
-- url     : https://prove2.me/submissions/8c15a616-17c8-4478-8e5d-90e115b19141

import Mathlib
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSecGeneric
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Theorems.hex_19.hex_3f.Thm_GlobalTheory_HomDescent_exists_isMonHom_pull
import Theorems.hex_72.hex_47.Thm_GlobalTheory_HomDescent_isTangent_comp
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumInh
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace GlobalTheory.CM.NumInh
theorem _root_.solution {P P' : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) (F' : GenFib P') (f : P.A ⟶ P'.A) [IsMonHom f] :
    ∃ M, F.IsDiffOf F' f M := by
  obtain ⟨f₀, _, e⟩ := HomDescent.exists_isMonHom_pull F.fib.2.1 F'.fib.2.1 f
  have := F'.P₀.isAb.comm
  have tan : ∀ i, IsTangent (F.v i ≫ f₀) := fun i => HomLinear.isTangent_comp f₀ (F.basis.1 i)
  choose m hm using fun i => (F'.basis.2 _ (tan i)).exists
  refine ⟨Fintype.linearCombination K m, fun u c ⟨hu, w, hw, hc⟩ =>
    ⟨HomLinear.isTangent_comp f hu, w ≫ f₀, ?_, ?_⟩⟩
  · unfold IsVecOver at hw ⊢
    rw [Over.comp_left, Category.assoc, e, ← Category.assoc, hw, Over.comp_left, Category.assoc]
  · refine (LieComb.lieComb_algebra K F'.P₀.A _ F'.v F'.basis.1).2.2.1 _ m _ c _ hm ?_
    obtain ⟨y, hy, rfl⟩ := hc
    exact ⟨fun i => y i ≫ f₀, fun i => by rw [Over.comp_left, hy, Category.assoc]; rfl,
      (map_list_prod (IsMonHom.monoidHom f₀ (epsR K)) _).trans (by rw [List.map_ofFn]; rfl)⟩
end GlobalTheory.CM.NumInh
