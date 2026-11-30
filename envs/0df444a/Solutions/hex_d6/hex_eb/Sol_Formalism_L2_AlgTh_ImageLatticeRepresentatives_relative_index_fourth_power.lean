-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.relative_index_fourth_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:37.963777+00:00
-- url     : https://prove2.me/submissions/23426d7f-445d-4c6a-9c97-4010192d7f5d

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_84.hex_b3.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_relIdx_eq_card
import Theorems.hex_07.hex_0b.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_asm_injective
import Theorems.hex_34.hex_53.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_representatives_fourth_power
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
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



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup (n → ℂ)} (h12 : relIdx Λ₁ Λ₂ ≠ 0) :
    relIdx (pow4 Λ₁) (pow4 Λ₂) = relIdx Λ₁ Λ₂ ^ 4 := by
  classical
  have hfin : Finite (Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) := Nat.finite_of_card_ne_zero h12
  letI := Fintype.ofFinite (Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂)
  let S : Finset (n → ℂ) := Finset.univ.image fun q : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂ => ((Quotient.out q : Λ₂) : n → ℂ)
  have hS : IsReps Λ₁ Λ₂ S := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      exact (Quotient.out q).2
    · intro x hx y hy hxy
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hy
      have hq : q = q' := by
        rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q']
        apply (QuotientAddGroup.eq).2
        rw [AddSubgroup.mem_addSubgroupOf]
        have := Λ₁.neg_mem hxy
        simpa [sub_eq_add_neg, add_comm] using this
      rw [hq]
    · intro y hy
      let q : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂ := QuotientAddGroup.mk ⟨y, hy⟩
      refine ⟨((Quotient.out q : Λ₂) : n → ℂ), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have h1 : (QuotientAddGroup.mk (Quotient.out q) : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) = QuotientAddGroup.mk ⟨y, hy⟩ :=
        QuotientAddGroup.out_eq' q
      have h2 := (QuotientAddGroup.eq).1 h1
      rw [AddSubgroup.mem_addSubgroupOf] at h2
      simpa [sub_eq_add_neg, add_comm] using h2
  rw [relIdx_eq_card (representatives_fourth_power hS), relIdx_eq_card hS,
    Finset.card_image_of_injective _ asm_injective, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
