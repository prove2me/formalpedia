-- Prove2me | solution 1 for GlobalTheory.T.hermitianFockNorm_adjugateSubst_symm_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:12:03.232691+00:00
-- url     : https://prove2.me/submissions/4447605d-59a4-4dca-aca8-61bf2fc00825

import Mathlib
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFockNormAdjugateSubstSymmLe
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_c1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFockNormAdjugateSubstSymmLeStatement
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds
import Theorems.hex_64.hex_27.Thm_Formalism_L2_DIV_pb_invTrK_invTrK
import Theorems.hex_d7.hex_23.Thm_GlobalTheory_BrRat_isFunForm_map
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_CoefModel_eq_bot_or_top
import Theorems.hex_73.hex_3c.Thm_GlobalTheory_FunIsom_pairBK_extVec
import Theorems.hex_85.hex_7c.Thm_GlobalTheory_FunIsom_pairBK_funEquiv_extVec
import Theorems.hex_22.hex_c0.Thm_GlobalTheory_FunIsom_pairBK_inv
import Theorems.hex_f2.hex_d6.Thm_GlobalTheory_FunIsom_pairK_one_eq
import Theorems.hex_cd.hex_6d.Thm_GlobalTheory_FunObj_funEquiv_rel
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_FunObj_funRel_act
import Theorems.hex_51.hex_df.Thm_GlobalTheory_FunObj_isFunForm_funEquiv
import Theorems.hex_53.hex_0b.Thm_GlobalTheory_FunObj_isFunForm_iff_eq
import Theorems.hex_cc.hex_c0.Thm_GlobalTheory_ValCmp_dualIso_det_genM_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
namespace GlobalTheory.FunObj
section Tensor
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
omit [Fintype ι]
end Tensor
end GlobalTheory.FunObj
end
end
section
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
namespace GlobalTheory.FunObj
section Tensor
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
omit [Fintype ι]
end Tensor
end GlobalTheory.FunObj
end
end
section
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
namespace GlobalTheory.FunObj
section Tensor
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
end Tensor
end GlobalTheory.FunObj
end
end
section
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
namespace GlobalTheory.FunObj
section Main
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
theorem funEquiv_rhoK (g : ι → GL (Fin n) K) (F : VV K σ) :
    funEquiv σ (rhoK σ g F) = rhoK (fun τ => (σ τ).dual) (invTrK g) (funEquiv σ F) := by
  obtain ⟨G, h1, h2⟩ := funRel_act σ g F.1 F.2
  have e : G = (funEquiv σ F).1 := funRel_unique h1 (funEquiv_rel σ F)
  subst e
  exact Subtype.ext (funRel_unique (funEquiv_rel σ (rhoK σ g F)) h2)
end Main
end GlobalTheory.FunObj
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FunIsom
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem pairBK_funEquiv (σ : ι → DomWeight n) (a b : VV ℂ σ) :
    pairBK (fun τ => (σ τ).dual) (funEquiv σ a) (funEquiv σ b) = pairBK σ a b := by
  haveI : FiniteDimensional ℂ (VV ℂ σ) := Module.Finite.of_basis (bVV ℂ σ)
  have hnd := pairingBNondegenerate_holds ℂ ι n σ
  have hne : extVec σ ≠ 0 := fun h => by
    have := pairBK_extVec σ
    rw [h] at this
    simp at this
  haveI : Nontrivial (VV ℂ σ) := ⟨⟨_, _, hne⟩⟩
  let T : VV ℂ σ →ₗ[ℂ] VV ℂ σ :=
    (LinearMap.BilinForm.toDual (pairBK σ) hnd).symm.toLinearMap ∘ₗ
      (pairBK fun τ => (σ τ).dual).compl₁₂ (funEquiv σ).toLinearMap (funEquiv σ).toLinearMap
  have hp : ∀ v y, pairBK σ (T v) y = pairBK (fun τ => (σ τ).dual) (funEquiv σ v) (funEquiv σ y) := fun v y => by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.BilinForm.apply_toDual_symm_apply,
      LinearMap.compl₁₂_apply]
  have hT : ∀ (g : ι → GL (Fin n) ℂ) (v : VV ℂ σ), T (rhoK σ g v) = rhoK σ g (T v) := fun g v => by
    refine sub_eq_zero.1 (hnd.1 _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hp]
    obtain ⟨y', rfl⟩ : ∃ y', y = rhoK σ (invTrK g) y' :=
      ⟨rhoK σ (invTrK g)⁻¹ y, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]⟩
    rw [funEquiv_rhoK, funEquiv_rhoK, pb_invTrK_invTrK, pairBK_inv, ← hp]
    have h := pairBK_inv σ (invTrK g) (T v) y'
    rw [pb_invTrK_invTrK] at h
    exact h.symm
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  have hU := GlobalTheory.CoefModel.eq_bot_or_top σ (G := fun _ => 1) (fun _ => Matrix.PosDef.one) (Module.End.eigenspace T c)
    fun g _ x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hT, hx, map_smul]
  have hall : ∀ v, T v = c • v := fun v => by
    rcases hU with h | h
    · exact absurd h hc
    · exact Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
  have h1 : c = 1 := by
    have h := hp (extVec σ) (extVec σ)
    rwa [pairBK_funEquiv_extVec, hall, map_smul, LinearMap.smul_apply, pairBK_extVec, smul_eq_mul, mul_one] at h
  rw [← hp, hall, h1, one_smul]
end GlobalTheory.FunIsom
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FunIsom
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem pairK_funEquiv (σ : ι → DomWeight n) (a b : VV ℂ σ) :
    pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (funEquiv σ a) (funEquiv σ b) =
      pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) a b := by
  have h := (isFunForm_iff_eq σ _ _).1 (GlobalTheory.BrRat.isFunForm_map (starRingEnd ℂ) σ (isFunForm_funEquiv σ a))
  rw [pairK_one_eq, pairK_one_eq, ← pairBK_funEquiv σ]
  congr 2
end GlobalTheory.FunIsom
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FunIsom
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem pairK_funEquiv_symm_le : ∀ {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → DomWeight n) (w : VV ℂ fun τ => (σ τ).dual),
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) ((GlobalTheory.FunObj.funEquiv σ).symm w) ((GlobalTheory.FunObj.funEquiv σ).symm w)).re ≤
      (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) w w).re := by
  intro ι _ n σ w
  rw [← pairK_funEquiv σ, LinearEquiv.apply_symm_apply]
end GlobalTheory.FunIsom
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → DomWeight n) (w : VV ℂ fun τ => (σ τ).dual),
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) ((GlobalTheory.FunObj.funEquiv σ).symm w) ((GlobalTheory.FunObj.funEquiv σ).symm w)).re ≤
      (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) w w).re := by
  first | exact @GlobalTheory.FunIsom.pairK_funEquiv_symm_le | exact GlobalTheory.FunIsom.pairK_funEquiv_symm_le | (intros; apply GlobalTheory.FunIsom.pairK_funEquiv_symm_le <;> assumption)
