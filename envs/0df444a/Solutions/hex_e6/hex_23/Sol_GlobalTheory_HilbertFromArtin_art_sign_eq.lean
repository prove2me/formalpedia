-- Prove2me | solution 1 for GlobalTheory.HilbertFromArtin.art_sign_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:17.84943+00:00
-- url     : https://prove2.me/submissions/d8a1e4cf-4d5a-4843-8c78-c433ff6f69f5

import Mathlib
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_ef.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlaceStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Theorems.hex_a5.hex_1b.Thm_GlobalTheory_HilbertFromArtin_art_sign_mem
import Theorems.hex_7a.hex_37.Thm_GlobalTheory_HilbertFromArtin_isReal_of_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_GabSep_eq_one_of_forall_isOpen_subgroup
import Theorems.hex_54.hex_03.Thm_GlobalTheory_T_infIdele_neg_one_not_mem_closure_principal_identityComponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.NormCompat Neutral.HilbertClassField
open GlobalTheory GlobalTheory.HilbertFromArtin
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {art : Ideles E →* Gab E Ω}
namespace GlobalTheory.HilbertFromArtin
theorem _root_.solution (ha : IsGlobalArtin art) (j : Ω →+* ℂ) (c : G E Ω) (hc : ∀ x, j (c x) = starRingEnd ℂ (j x)) :
    art (infIdele E (InfinitePlace.mk (j.comp (algebraMap E Ω))) (-1)) = GlobalTheory.HeckeGal.toAb E Ω c := by
  have hg1 : art (infIdele E (InfinitePlace.mk (j.comp (algebraMap E Ω))) (-1)) ≠ 1 := fun h =>
    GlobalTheory.T.infIdele_neg_one_not_mem_closure_principal_identityComponent E _ (isReal_of_conj j c hc) (ha.ker ▸ h)
  have hmem := fun U hU => art_sign_mem ha U hU j c hc
  generalize art (infIdele E (InfinitePlace.mk (j.comp (algebraMap E Ω))) (-1)) = g at hg1 hmem
  have hcc : c * c = 1 := AlgEquiv.ext fun x => j.injective (by
    rw [AlgEquiv.mul_apply, hc, hc, Complex.conj_conj, AlgEquiv.one_apply])
  have hd : GlobalTheory.HeckeGal.toAb E Ω c * GlobalTheory.HeckeGal.toAb E Ω c = 1 := by rw [← map_mul, hcc, map_one]
  generalize GlobalTheory.HeckeGal.toAb E Ω c = d at hd hmem
  by_contra hne
  have hg2 : g * d ≠ 1 := fun h => hne (mul_right_cancel (h.trans hd.symm))
  obtain ⟨U₁, h₁, g₁⟩ : ∃ U : Subgroup (Gab E Ω), IsOpen (U : Set (Gab E Ω)) ∧ g ∉ U := by
    by_contra! h
    exact hg1 (GlobalTheory.GabSep.eq_one_of_forall_isOpen_subgroup E Ω g h)
  obtain ⟨U₂, h₂, g₂⟩ : ∃ U : Subgroup (Gab E Ω), IsOpen (U : Set (Gab E Ω)) ∧ g * d ∉ U := by
    by_contra! h
    exact hg2 (GlobalTheory.GabSep.eq_one_of_forall_isOpen_subgroup E Ω _ h)
  let V := U₁ ⊓ U₂
  let U : Subgroup (Gab E Ω) :=
    { carrier := {x | x ∈ V ∨ x * d ∈ V}
      one_mem' := Or.inl V.one_mem
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl (V.mul_mem ha hb)
        · exact Or.inr (mul_assoc a b d ▸ V.mul_mem ha hb)
        · exact Or.inr (mul_right_comm a d b ▸ V.mul_mem ha hb)
        · refine Or.inl ?_
          have := V.mul_mem ha hb
          rwa [mul_mul_mul_comm, hd, mul_one] at this
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl (V.inv_mem ha)
        · refine Or.inr ?_
          have := V.inv_mem ha
          rwa [mul_inv, inv_eq_of_mul_eq_one_right hd] at this }
  have hU : IsOpen (U : Set (Gab E Ω)) := Subgroup.isOpen_mono (H₁ := V) (fun _ h => Or.inl h) (h₁.inter h₂)
  rcases hmem U hU (Or.inr (hd ▸ V.one_mem)) with h | h
  · exact g₁ h.1
  · exact g₂ h.2
end GlobalTheory.HilbertFromArtin
