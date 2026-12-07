-- Prove2me | solution 1 for GlobalTheory.ModelDom.dim_le_of_birational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:44:51.870409+00:00
-- url     : https://prove2.me/submissions/fde200b6-c74c-4600-9e32-6795d00646dc

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Theorems.hex_c4.hex_4d.Thm_GlobalTheory_ModelDom_ringKrullDim_le_of_isAlgebraic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c7.hex_40.Thm_GlobalTheory_apply_genericPoint_of_isDominant
import Theorems.hex_c2.hex_28.Thm_GlobalTheory_isFractionRing_stalk_of_eq_genericPoint
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ModelDom
namespace GlobalTheory.ModelDom
theorem _root_.solution {N M : Scheme.{0}} [IsIntegral N] [IsIntegral M] [IsLocallyNoetherian M] (π : N ⟶ M)
    [LocallyOfFiniteType π] [IsDominant π] [IsIso (π.stalkMap (genericPoint N))] :
    topologicalKrullDim N ≤ topologicalKrullDim M := by
  have hd : ∀ {Z : Scheme.{0}} (U : Z.Opens), IsAffineOpen U →
      topologicalKrullDim (U : Set Z) = ringKrullDim Γ(Z, U) := fun {Z} U hU => by
    rw [topologicalKrullDim_eq_of_isEmbedding hU.fromSpec.isOpenEmbedding.isEmbedding hU.range_fromSpec]
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(Z, U))
  refine topologicalKrullDim_le_of_forall_exists_isOpen fun x => ?_
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.1 M.isBasis_affineOpens (Opens.mem_top (π x))
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 N.isBasis_affineOpens (show x ∈ π ⁻¹ᵁ U from hxU)
  refine ⟨V, V.isOpen, hxV, ?_⟩
  refine le_trans ?_ (topologicalKrullDim_subspace_le M (U : Set M))
  rw [hd U hU, hd V hV]
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have : IsNoetherianRing Γ(M, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI := (π.appLE U V hVU).hom.toAlgebra
  have : Algebra.FiniteType Γ(M, U) Γ(N, V) := π.finiteType_appLE hU hV hVU
  have hη := apply_genericPoint_of_isDominant π
  have hηV : genericPoint N ∈ V :=
    ((genericPoint_spec N).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hxV⟩
  have hyU : π (genericPoint N) ∈ U := hVU hηV
  letI := M.presheaf.algebra_section_stalk (U := U) ⟨_, hyU⟩
  have hfr := isFractionRing_stalk_of_eq_genericPoint hU _ hyU hη
  have hgerm (a : Γ(M, U)) : π.stalkMap (genericPoint N) (M.presheaf.germ U _ hyU a) =
      N.presheaf.germ V (genericPoint N) hηV (π.appLE U V hVU a) := by
    rw [π.germ_stalkMap_apply U _ hyU a, Scheme.Hom.appLE, CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
  have hbij : Function.Bijective (π.stalkMap (genericPoint N)) := ConcreteCategory.bijective_of_isIso _
  have hinj : Function.Injective (algebraMap Γ(M, U) Γ(N, V)) := fun a a' h => by
    have h' : π.appLE U V hVU a = π.appLE U V hVU a' := h
    apply germ_injective_of_isIntegral M _ hyU
    apply hbij.1
    rw [hgerm, hgerm, h']
  have : FaithfulSMul Γ(M, U) Γ(N, V) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let φ : Γ(N, V) ⟶ M.presheaf.stalk (π (genericPoint N)) :=
    N.presheaf.germ V (genericPoint N) hηV ≫ inv (π.stalkMap (genericPoint N))
  have hφ (c : Γ(N, V)) : π.stalkMap (genericPoint N) (φ c) = N.presheaf.germ V (genericPoint N) hηV c := by
    rw [← CommRingCat.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let ψ : Γ(N, V) →ₐ[Γ(M, U)] M.presheaf.stalk (π (genericPoint N)) :=
    { φ.hom with
      commutes' := fun a ↦ hbij.1 ((hφ _).trans (hgerm a).symm) }
  have hψ : Function.Injective ψ := fun a b h => by
    apply germ_injective_of_isIntegral N _ hηV
    rw [← hφ, ← hφ]
    exact congrArg _ h
  have : Algebra.IsAlgebraic Γ(M, U) (M.presheaf.stalk (π (genericPoint N))) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(M, U))
  have : Algebra.IsAlgebraic Γ(M, U) Γ(N, V) := Algebra.IsAlgebraic.of_injective ψ hψ
  exact ringKrullDim_le_of_isAlgebraic _ _
end GlobalTheory.ModelDom
