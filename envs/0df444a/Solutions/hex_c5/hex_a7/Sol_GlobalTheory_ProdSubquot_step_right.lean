-- Prove2me | solution 1 for GlobalTheory.ProdSubquot.step_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:21:11.123311+00:00
-- url     : https://prove2.me/submissions/bbf0e685-1844-44c2-b1a7-ac31ba2e6df8

import Mathlib
import Definitions.hex_b7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientOfExactMiddleIrreducibleStatement
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PropertyDescendsFiniteLengthToIrreducibleSubquotStatement
import Definitions.hex_8f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesInjectiveAndExactnessStatement
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Theorems.hex_df.hex_df.Thm_GlobalTheory_ProdSubquot_subquot_dichotomy
import Theorems.hex_d1.hex_ed.Thm_GlobalTheory_ProdSubquot_exists_irreducible_of_pred
import Theorems.hex_9e.hex_e7.Thm_P2M_GlobalTheory_ProdSubquot_prod__exact_right_d4be5d6742fb
import Theorems.hex_a3.hex_72.Thm_P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ProdSubquot
namespace GlobalTheory.ProdSubquot
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ} (π : Irr k (r + t)) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ (GL (Fin r) k) V) (ρ₂ : Representation ℂ (GL (Fin t) k) W)
    (hf₂ : HasFiniteLength ρ₂) (hπ : IsSubquotient π.π (prod₂ ρ₁ ρ₂)) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (σ : Representation ℂ (GL (Fin t) k) Y),
      σ.IsIrreducible ∧ IsSubquotient σ ρ₂ ∧ IsSubquotient π.π (prod₂ ρ₁ σ) := by
  refine exists_irreducible_of_pred (GL (Fin t) k) W ρ₂
    (fun Y _ _ σ => IsSubquotient π.π (prod₂ ρ₁ σ)) hf₂ ?_ ?_ ?_ hπ
  · intro Y Y' _ _ _ _ σ σ' f hf h
    obtain ⟨I, hI, -⟩ := prod₂_exact_right k r t V Y Y' ρ₁ σ σ' f hf
    exact h.trans (IsSubquotient.of_injective I hI)
  · intro Y _ _ σ h
    exact (nontrivial_of_prod₂ π ρ₁ σ h).2
  · intro A B hBA h
    let i : B.toRepresentation.IntertwiningMap A.toRepresentation :=
      ⟨Submodule.inclusion hBA, fun _ => rfl⟩
    let q : A.toRepresentation.IntertwiningMap (subQuot A B) := ⟨Submodule.mkQ _, fun _ => rfl⟩
    obtain ⟨I, hI, hQ⟩ := prod₂_exact_right k r t V B.toSubmodule A.toSubmodule ρ₁ B.toRepresentation
      A.toRepresentation i (Submodule.inclusion_injective hBA)
    obtain ⟨Q, hQ'⟩ := hQ _ (subQuot A B) q (Submodule.Quotient.mk_surjective _)
      (fun a => (Submodule.Quotient.mk_eq_zero (B.toSubmodule.comap A.toSubmodule.subtype)).2 a.2) (by
      intro b hb
      exact ⟨⟨b.1, (Submodule.Quotient.mk_eq_zero (B.toSubmodule.comap A.toSubmodule.subtype)).1 hb⟩,
        Subtype.ext rfl⟩)
    exact subquot_dichotomy _ _ _ _ _ π.π _ _ _ I Q π.irr hQ' h
end GlobalTheory.ProdSubquot
