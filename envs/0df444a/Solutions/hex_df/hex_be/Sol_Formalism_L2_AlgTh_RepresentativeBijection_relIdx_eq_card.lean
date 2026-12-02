-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.relIdx_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:48:47.600904+00:00
-- url     : https://prove2.me/submissions/6535e7a3-8418-4c99-b150-9ce30ab4bfa7

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
namespace RepresentativeBijection
section Reps
variable {V : Type} [AddCommGroup V]
private theorem bijective_mk_of_isReps {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) :
    Function.Bijective (fun x : {x // x ∈ S} =>
      (QuotientAddGroup.mk (⟨x.1, hS.1 x.1 x.2⟩ : Λ₂) : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂)) := by
  have h2 := hS.2.1
  have h3 := hS.2.2
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg] at hxy
    have h' := Λ₁.neg_mem hxy
    rw [neg_add, neg_neg, ← sub_eq_add_neg] at h'
    exact Subtype.ext (h2 x hx y hy h')
  · intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx, hzx⟩ := h3 z hz
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg]
    rwa [neg_add_eq_sub]
end Reps
section Slices
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
end Slices
section Std
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] [DecidableEq M] [DecidableEq M'] (e : M' ≃ M × I)
end Std
section Pow
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
end Pow
end RepresentativeBijection
open RepresentativeBijection
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {V : Type} [AddCommGroup V]
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) :
    relIdx Λ₁ Λ₂ = S.card := by
  classical
  calc relIdx Λ₁ Λ₂ = Nat.card (Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) := rfl
    _ = Nat.card {x // x ∈ S} := (Nat.card_congr (Equiv.ofBijective _ (bijective_mk_of_isReps hS))).symm
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
end Formalism.L2.AlgTh.RepresentativeBijection
