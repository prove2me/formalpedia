-- Prove2me | solution 1 for GlobalTheory.JacTransport.homLeOne_jacU_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:47.01284+00:00
-- url     : https://prove2.me/submissions/2f3b12af-f4ce-46ed-9891-0759dfa6db39

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_7d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomEquivTransfer
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_88.hex_37.Thm_GlobalTheory_CoverDS_HasTypes_of_equiv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0e.hex_ec.Thm_GlobalTheory_IndLineGL_HomLeOne_of_equiv
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_LocGL_IsGenericFor_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacTransport
namespace GlobalTheory.JacTransport
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (P Q P₁ : Type) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup P₁] [Module ℂ P₁] (π : Representation ℂ (GL (Fin n) k) P)
    (π' : Representation ℂ (GL (Fin n) k) Q) (σ₁ : Representation ℂ (GL (Fin m) k) P₁) (ξ₁ ξ₂ : kˣ →* ℂˣ),
    Nonempty (π.Equiv π') →
    HomLeOne (jac e π') (twist (leviTgt σ₁ ξ₁ ξ₂) (deltaHalf k fun i : Fin 3 => Fin (blk3 m i))⁻¹) →
    HomLeOne (jacU e π) (leviTgt σ₁ ξ₁ ξ₂) := by
  intro k _ _ _ _ n m e P Q P₁ _ _ _ _ _ _ π π' σ₁ ξ₁ ξ₂ ⟨φ⟩ h
  let f := jacMap e φ.toIntertwiningMap
  let g := jacMap e φ.symm.toIntertwiningMap
  have hgf : ∀ x, g (f x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (φ.symm (φ v)) = Submodule.Quotient.mk v
      congr 1
      exact φ.toLinearEquiv.symm_apply_apply v
  have hfg : ∀ x, f (g x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (φ (φ.symm v)) = Submodule.Quotient.mk v
      congr 1
      exact φ.toLinearEquiv.apply_symm_apply v
  let L : Jacquet π (unipRad k e) ≃ₗ[ℂ] Jacquet π' (unipRad k e) :=
    { f.toLinearMap with invFun := g, left_inv := hgf, right_inv := hfg }
  let Φ : (jac e π).Equiv (jac e π') := Representation.Equiv.mk L fun x => f.isIntertwining' x
  have h1 := HomLeOne.of_equiv Φ h
  intro μ μ'
  exact h1 (twistMap μ _) (twistMap μ' _)
end GlobalTheory.JacTransport
