-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.A.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:56:41.709764+00:00
-- url     : https://prove2.me/submissions/d9681198-b265-45a6-8d59-245bf142852a

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_ca.hex_18.Thm_GlobalTheory_MemLoc_CrisMap_exists_extend
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_8c.hex_a5.Thm_GroundTheory_Automorphic_UnitaryRep_continuous_of_continuousAt_one
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
section Ext
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
private theorem exists_extend (R : Subgroup H) (f : R →* ℂˣ) : ∃ g : H →* ℂˣ, ∀ x : R, g x = f x := by
  haveI : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj (Additive ℂˣ) ℤ fun {k} hk x => by
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hx : ((Additive.toMul x : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    refine ⟨Additive.ofMul (Units.mk0 (Complex.exp (Complex.log (Additive.toMul x : ℂˣ) / k)) (Complex.exp_ne_zero _)), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    change ((Units.mk0 (Complex.exp (Complex.log (Additive.toMul x : ℂˣ) / k)) (Complex.exp_ne_zero _) ^ k : ℂˣ) : ℂ) = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul, mul_div_cancel₀ _ hk', Complex.exp_log hx]
  have hI := AddCommGrpCat.injective_of_divisible (Additive ℂˣ)
  let i : AddCommGrpCat.of (Additive R) ⟶ AddCommGrpCat.of (Additive H) :=
    AddCommGrpCat.ofHom (MonoidHom.toAdditive R.subtype)
  let j : AddCommGrpCat.of (Additive R) ⟶ AddCommGrpCat.of (Additive ℂˣ) :=
    AddCommGrpCat.ofHom (MonoidHom.toAdditive f)
  haveI : CategoryTheory.Mono i := (AddCommGrpCat.mono_iff_injective i).2 fun a b h => by
    exact Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h))
  refine ⟨MonoidHom.toAdditive.symm (CategoryTheory.Injective.factorThru j i).hom, fun x => ?_⟩
  have := CategoryTheory.Injective.comp_factorThru j i
  exact congrArg (fun t => t.hom (Additive.ofMul x)) this
end Ext
section Field
variable {E : Type} [Field E] [NumberField E]
end Field
end UpperTheory.ConvolutionTheory.RankTwoDescent.A
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.A
theorem _root_.solution (n : G →* H) (hn : Continuous n) (ho : IsOpen (n.range : Set H)) (ψ : G →* ℂˣ)
    (hψ : Continuous ψ) (hk : n.ker ≤ ψ.ker) : ∃ χ : H →* ℂˣ, Continuous χ ∧ ∀ g, χ (n g) = ψ g := by
  have hs : Function.Surjective n.rangeRestrict := n.rangeRestrict_surjective
  have hc : Continuous n.rangeRestrict := hn.subtype_mk _
  haveI : LocallyCompactSpace n.range := ho.locallyCompactSpace
  have hop : IsOpenMap n.rangeRestrict := MonoidHom.isOpenMap_of_sigmaCompact _ hs hc
  have hq := hop.isQuotientMap hc hs
  let f : n.range →* ℂˣ := n.rangeRestrict.liftOfSurjective hs ⟨ψ, by rwa [MonoidHom.ker_rangeRestrict]⟩
  have hf : ∀ g, f (n.rangeRestrict g) = ψ g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hfc : Continuous f := hq.continuous_iff.2 (by convert hψ using 1; funext g; exact hf g)
  obtain ⟨χ, hχ⟩ := exists_extend n.range f
  refine ⟨χ, continuous_of_continuousAt_one χ ?_, fun g => ?_⟩
  · have h1 : ContinuousOn χ (n.range : Set H) := by
      rw [continuousOn_iff_continuous_restrict]
      exact hfc.congr fun x => (hχ x).symm
    exact h1.continuousAt (ho.mem_nhds (one_mem _))
  · exact (hχ (n.rangeRestrict g)).trans (hf g)
end UpperTheory.ConvolutionTheory.RankTwoDescent.A
