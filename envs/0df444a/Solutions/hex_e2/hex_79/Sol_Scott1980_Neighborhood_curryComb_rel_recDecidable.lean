-- Prove2me | solution 1 for Scott1980.Neighborhood.curryComb_rel_recDecidable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:14.868052+00:00
-- url     : https://prove2.me/submissions/d098e152-67df-4ae8-8b9b-c424d73b10a9

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_0f.hex_3d.Thm_Scott1980_Neighborhood_curryIso_apply
import Theorems.hex_02.hex_10.Thm_Scott1980_Neighborhood_primrec_curryStepCode
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_d5.hex_c2.Thm_Domain_Recursive_REPred_or
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_be.hex_f6.Thm_Domain_Recursive_RecDecidable_natEq
import Theorems.hex_36.hex_11.Thm_Domain_Recursive_RecDecidable_not
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff
import Theorems.hex_fe.hex_fa.Thm_Domain_Recursive_RecDecidable_or
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_ee.hex_d5.Thm_P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_b1.hex_7c.Thm_P2M_Scott1980_Neighborhood_P__apply_08427873dde2
import Theorems.hex_6f.hex_5e.Thm_P2M_Scott1980_Neighborhood_P__apply_626e77947050
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_df.hex_86.Thm_Scott1980_Neighborhood_Xenum_singleton
import Theorems.hex_dd.hex_71.Thm_Scott1980_Neighborhood_curry_rel_Xenum_iff
import Theorems.hex_27.hex_d1.Thm_Scott1980_Neighborhood_diagC_apply
import Theorems.hex_51.hex_72.Thm_Scott1980_Neighborhood_mem_Xenum_iff_map
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
import Theorems.hex_49.hex_30.Thm_Scott1980_Neighborhood_swapC_apply
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] P2M_Scott1980_Neighborhood_P__apply_08427873dde2
attribute [local simp] P2M_Scott1980_Neighborhood_P__apply_626e77947050
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.diagC_apply
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X
attribute [local simp] Scott1980.Neighborhood.swapC_apply



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution
    (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
    (P₂ : ComputablePresentation V₂) (gNa gNb gNc : ℕ → ℕ)
    (PA : ComputablePresentation (funSpace (prod V₀ V₁) V₂))
    (PB : ComputablePresentation (funSpace V₀ (funSpace V₁ V₂)))
    (Pc : ComputablePresentation (funSpace V₁ V₂))
    (hPAX : PA.X = Xenum (prodPresentation P₀ P₁) P₂ gNa)
    (hPBX : PB.X = Xenum P₀ Pc gNb)
    (hPcX : Pc.X = Xenum P₁ P₂ gNc)
    (hgNa : ∀ c, gNa c = 1 ↔
      (stepFun (funListOf (prodPresentation P₀ P₁) P₂ (decodeList c))
        : Set (ApproximableMap (prod V₀ V₁) V₂)).Nonempty)
    (hgNc : ∀ c, gNc c = 1 ↔
      (stepFun (funListOf P₁ P₂ (decodeList c)) : Set (ApproximableMap V₁ V₂)).Nonempty)
    (hgNbp : Nat.Primrec gNb) (hgNcp : Nat.Primrec gNc) :
    RecDecidable₂ (fun n m => (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m)) := by
  -- The explicit neighbourhood relation, written out over the coded entries.
  have hcomb : ∀ n m, (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m) ↔
      (gNb m = 1 → ∀ e ∈ decodeList m, gNc e.unpair.2 = 1 →
        ∀ e' ∈ decodeList e.unpair.2, PA.X n ⊆ PA.X (curryStepCode e.unpair.1 e')) := by
    intro n m
    have hstep1 : (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m) ↔
        curry (toApproxMap ((funSpace (prod V₀ V₁) V₂).principal (PA.mem_X n))) ∈ PB.X m := by
      constructor
      · rintro ⟨hG, hH⟩
        rw [curryIso_apply, mem_toFilter] at hH
        exact hH.2
      · intro h
        exact ⟨PA.mem_X n, by rw [curryIso_apply, mem_toFilter]; exact ⟨PB.mem_X m, h⟩⟩
    rw [hstep1, hPBX, mem_Xenum_iff_map P₀ Pc gNb
      (curry (toApproxMap ((funSpace (prod V₀ V₁) V₂).principal (PA.mem_X n)))) m]
    apply imp_congr_right; intro _
    apply forall_congr'; intro e
    apply imp_congr_right; intro _
    rw [hPcX, curry_rel_Xenum_iff P₀ P₁ P₂ gNc hgNc
      (toApproxMap ((funSpace (prod V₀ V₁) V₂).principal (PA.mem_X n))) e.unpair.1 e.unpair.2]
    apply imp_congr_right; intro _
    apply forall_congr'; intro e'
    apply imp_congr_right; intro _
    have hstepeq : step (prodNbhd (P₀.X e.unpair.1) (P₁.X e'.unpair.1)) (P₂.X e'.unpair.2)
        = PA.X (curryStepCode e.unpair.1 e') := by
      have hs := Xenum_singleton (prodPresentation P₀ P₁) P₂ gNa hgNa
        (Nat.pair e.unpair.1 e'.unpair.1) e'.unpair.2
      rw [prodPresentation_X, unpair_pair_fst, unpair_pair_snd] at hs
      rw [hPAX]; exact hs.symm
    rw [toApproxMap_rel, mem_principal, hstepeq]
    exact ⟨fun h => h.2, fun h => ⟨PA.mem_X _, h⟩⟩
  -- The right-hand side is recursively decidable.
  have q1_dec : RecDecidable₂ (fun e' p =>
      PA.X p.unpair.1 ⊆ PA.X (curryStepCode p.unpair.2 e')) := by
    have hr : Nat.Primrec (fun w => Nat.pair w.unpair.2.unpair.1
        (curryStepCode w.unpair.2.unpair.2 w.unpair.1)) :=
      (Nat.Primrec.left.comp Nat.Primrec.right).pair
        (primrec_curryStepCode (Nat.Primrec.right.comp Nat.Primrec.right) Nat.Primrec.left)
    refine RecDecidable.of_iff (fun w => ?_) (RecDecidable.comp PA.incl_computable hr)
    simp only [unpair_pair_fst, unpair_pair_snd]
  have dInner := q1_dec.bForallList
  have dMid : RecDecidable₂ (fun e n =>
      gNc e.unpair.2 = 1 → ∀ e' ∈ decodeList e.unpair.2,
        PA.X n ⊆ PA.X (curryStepCode e.unpair.1 e')) := by
    have hg_mid : Nat.Primrec (fun s => Nat.pair s.unpair.1.unpair.2
        (Nat.pair s.unpair.2 s.unpair.1.unpair.1)) :=
      (Nat.Primrec.right.comp Nat.Primrec.left).pair
        (Nat.Primrec.right.pair (Nat.Primrec.left.comp Nat.Primrec.left))
    have B1 : RecDecidable (fun s => ∀ e' ∈ decodeList s.unpair.1.unpair.2,
        PA.X s.unpair.2 ⊆ PA.X (curryStepCode s.unpair.1.unpair.1 e')) := by
      refine RecDecidable.of_iff (fun s => ?_) (RecDecidable.comp dInner hg_mid)
      simp only [unpair_pair_fst, unpair_pair_snd]
    have guard1 : RecDecidable (fun s => gNc s.unpair.1.unpair.2 = 1) :=
      RecDecidable.natEq (hgNcp.comp (Nat.Primrec.right.comp Nat.Primrec.left))
        (Nat.Primrec.const 1)
    refine RecDecidable.of_iff (fun s => ?_) (guard1.not.or B1)
    exact Decidable.imp_iff_not_or
  have dOuter := dMid.bForallList
  refine RecDecidable.of_iff (fun t => hcomb t.unpair.1 t.unpair.2) ?_
  have hswap2 : Nat.Primrec (fun t => Nat.pair t.unpair.2 t.unpair.1) :=
    Nat.Primrec.right.pair Nat.Primrec.left
  have B2 : RecDecidable (fun t => ∀ e ∈ decodeList t.unpair.2, gNc e.unpair.2 = 1 →
      ∀ e' ∈ decodeList e.unpair.2, PA.X t.unpair.1 ⊆ PA.X (curryStepCode e.unpair.1 e')) := by
    refine RecDecidable.of_iff (fun t => ?_) (RecDecidable.comp dOuter hswap2)
    simp only [unpair_pair_fst, unpair_pair_snd]
  have guard2 : RecDecidable (fun t => gNb t.unpair.2 = 1) :=
    RecDecidable.natEq (hgNbp.comp Nat.Primrec.right) (Nat.Primrec.const 1)
  refine RecDecidable.of_iff (fun t => ?_) (guard2.not.or B2)
  exact Decidable.imp_iff_not_or
end Scott1980.Neighborhood
