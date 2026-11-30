-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.RedInv.step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:13:09.619933+00:00
-- url     : https://prove2.me/submissions/b5687aa3-259b-400f-8f3b-c8202d298634

module
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Definitions.hex_42.hex_0d.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorModel
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_fe.hex_9e.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_internal_symm
public import Theorems.hex_3d.hex_54.Thm_LeanPool_K5MinorFreeChoosability_r_eq_of_sameCycle
public import Theorems.hex_31.hex_37.Thm_LeanPool_K5MinorFreeChoosability_RedInv_finish
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_b6.hex_37.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_merge
public import Theorems.hex_62.hex_30.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_mul_swap_right
public import Theorems.hex_e9.hex_70.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_removeFromCycle
public import Theorems.hex_d8.hex_ea.Thm_LeanPool_K5MinorFreeChoosability_mulSwap_mulSwap
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
public import Theorems.hex_9e.hex_54.Thm_LeanPool_K5MinorFreeChoosability_sameCycle_mulSwap_of_not
public import Theorems.hex_5f.hex_33.Thm_LeanPool_K5MinorFreeChoosability_sameCycle_of_sameCycle_mulSwap
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable (M : MinorModel G H) (inK : G.Dart → Prop)
variable {M inK}
variable [DecidableEq V]
namespace LeanPool.K5MinorFreeChoosability
namespace RedInv
theorem _root_.solution [Finite G.Dart] {A : Finset G.Dart} {σ α : Perm G.Dart}
    {r : V → V} (I : RedInv M inK A σ α r) {z : G.Dart} (hzA : z ∈ A) (hzK : ¬ inK z)
    (hKsymm : ∀ z, inK z → inK z.symm) :
    ∃ σ' α' r', RedInv M inK ((A.erase z).erase z.symm) σ' α' r' ∧
      eulerDefect σ' α' ≤ eulerDefect σ α := by
  have hzz : z ≠ z.symm := (SimpleGraph.Dart.symm_ne z).symm
  have hz'A : z.symm ∈ A := I.symm_mem z hzA
  have hαz : α z = z.symm := I.α_eq z hzA
  have hαz' : α z.symm = z := by rw [I.α_eq _ hz'A, SimpleGraph.Dart.symm_symm]
  by_cases hcase : M.Internal z ∧ r z.fst ≠ r z.snd
  · -- contraction
    obtain ⟨hint, hne⟩ := hcase
    set a := z.fst
    set b := z.snd
    let r' : V → V := fun x => if r x = r b then r a else r x
    have hr'resp : ∀ x y, r x = r y → r' x = r' y := by
      intro x y h; simp only [r', h]
    have hr'a : r' a = r a := by simp [r']
    have hr'b : r' b = r a := by simp [r']
    have hnot : ¬ SameCycle σ z z.symm := fun h => hne (r_eq_of_sameCycle I.r_rot h)
    set σ₁ := σ * swap z z.symm
    have hzz₁ : SameCycle σ₁ z z.symm := sameCycle_mulSwap_of_not hnot
    have hle : ∀ {x y}, SameCycle σ x y → SameCycle σ₁ x y := by
      intro x y h
      have h' : SameCycle (σ₁ * swap z z.symm) x y := by
        simp only [σ₁]; rwa [mulSwap_mulSwap]
      exact sameCycle_of_sameCycle_mulSwap hzz₁ h'
    refine ⟨_, _, r', I.finish hzA hzK hKsymm (σ₁ := σ₁) ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro u hu
      have h1 : u ≠ z := fun h => hu (h ▸ hzA)
      have h2 : u ≠ z.symm := fun h => hu (h ▸ hz'A)
      simp only [σ₁, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      exact (I.fix_out u hu).1
    · intro u
      simp only [σ₁, Perm.mul_apply]
      by_cases h1 : u = z
      · rw [h1, swap_apply_left]
        rw [hr'resp _ _ (I.r_rot z.symm)]
        change r' b = r' a
        rw [hr'a, hr'b]
      by_cases h2 : u = z.symm
      · rw [h2, swap_apply_right]
        rw [hr'resp _ _ (I.r_rot z)]
        change r' a = r' b
        rw [hr'a, hr'b]
      · rw [swap_apply_of_ne_of_ne h1 h2]
        exact hr'resp _ _ (I.r_rot u)
    · intro u hu v hv _ _ _ _ huv
      simp only [r'] at huv
      have hzb : r z.symm.fst = r b := rfl
      by_cases hu' : r u.fst = r b <;> by_cases hv' : r v.fst = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact hle (I.cyc u hu v hv (hu'.trans hv'.symm))
      · have k1 := hle (I.cyc u hu _ hz'A (hu'.trans hzb.symm))
        have k2 := hle (I.cyc _ hzA v hv huv)
        exact (k1.trans hzz₁.symm).trans k2
      · have k1 := hle (I.cyc u hu _ hzA huv)
        have k2 := hle (I.cyc _ hz'A v hv (hzb.trans hv'.symm))
        exact (k1.trans hzz₁).trans k2
      · exact hle (I.cyc u hu v hv huv)
    · intro u v huv
      have hab : M.SameBranch a b := by
        obtain ⟨w, h1, h2⟩ := hint
        exact Or.inr ⟨w, h1, h2⟩
      simp only [r'] at huv
      by_cases hu' : r u = r b <;> by_cases hv' : r v = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact I.r_inj u v (hu'.trans hv'.symm)
      · exact (I.r_inj u b hu').trans (hab.symm.trans (I.r_inj a v huv))
      · exact (I.r_inj u a huv).trans (hab.trans (I.r_inj b v hv'.symm))
      · exact I.r_inj u v huv
    · intro u hu hint'
      rcases hu with hu | rfl | rfl
      · exact hr'resp _ _ (I.internal u hu hint')
      · change r' a = r' b
        rw [hr'a, hr'b]
      · change r' b = r' a
        rw [hr'a, hr'b]
    · calc eulerDefect (removeFromCycle (removeFromCycle σ₁ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ₁ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ₁ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_merge hzz hαz hαz' hnot
  · -- deletion
    refine ⟨_, _, r, I.finish hzA hzK hKsymm (σ₁ := σ) (fun u hu => (I.fix_out u hu).1)
      I.r_rot (fun u hu v hv _ _ _ _ h => I.cyc u hu v hv h) I.r_inj ?_, ?_⟩
    · intro u hu hint
      rcases hu with hu | rfl | rfl
      · exact I.internal u hu hint
      · by_contra h
        exact hcase ⟨hint, h⟩
      · rw [M.internal_symm] at hint
        by_contra h
        exact hcase ⟨hint, fun h' => h (by simpa using h'.symm)⟩
    · have hs : SameCycle α z z.symm := ⟨1, by simp [hαz]⟩
      calc eulerDefect (removeFromCycle (removeFromCycle σ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_mul_swap_right hzz hs
end RedInv
end LeanPool.K5MinorFreeChoosability
