-- Prove2me | solution 1 for NUS.CompressionState.exists_oriented_unit_pivot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:45:20.587052+00:00
-- url     : https://prove2.me/submissions/542d1c4e-73e4-4852-9603-b4c01f0fa63e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (r : Fin n → ℤ) (hr : r ∈ S.colLat P)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u))) :
    ∃ (r' : Fin n → ℤ) (_ : r' ∈ S.colLat P) (v : V)
        (parent : Option {u : V // u ≠ v}),
      st.basis.equivFun (Submodule.Quotient.mk r') (Sum.inr v) = 1 ∧
      (∀ u : {u : V // u ≠ v},
        st.basis.equivFun (Submodule.Quotient.mk r') (Sum.inr u.1) =
          if parent = some u then -1 else 0) ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r') (Sum.inl c)|) =
        ∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)| := by
  classical
  rcases hu with ⟨a, ha⟩ | ⟨a, b, hab, habr⟩ | ⟨a, ha⟩ | ⟨a, b, hab, habr⟩
  · refine ⟨r, hr, a, none, ?_, ?_, rfl⟩
    · have h := congrFun ha a
      change st.basis.repr (Submodule.Quotient.mk r) (Sum.inr a) = 1
      simpa [Pi.single_apply] using h
    · intro u
      have h := congrFun ha u.1
      change st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) = _
      simpa [Pi.single_apply, u.2] using h
  · let b' : {u : V // u ≠ a} := ⟨b, Ne.symm hab⟩
    refine ⟨r, hr, a, some b', ?_, ?_, rfl⟩
    · have h := congrFun habr a
      change st.basis.repr (Submodule.Quotient.mk r) (Sum.inr a) = 1
      simp [hab] at h ⊢
      exact h
    · intro u
      have h := congrFun habr u.1
      change st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) = _
      by_cases hub : u.1 = b
      · have hub' : b' = u := Subtype.ext hub.symm
        simp [hub', hub, Ne.symm hab] at h ⊢
        exact h
      · have hbu : b' ≠ u := fun h' => hub (congrArg Subtype.val h').symm
        simp [hbu, u.2, hub] at h ⊢
        exact h
  · refine ⟨-r, (S.colLat P).neg_mem hr, a, none, ?_, ?_, ?_⟩
    · have h := congrFun ha a
      change st.basis.repr (Submodule.Quotient.mk (-r)) (Sum.inr a) = 1
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      simpa [Pi.single_apply] using congrArg Neg.neg h
    · intro u
      have h := congrFun ha u.1
      change st.basis.repr (Submodule.Quotient.mk (-r)) (Sum.inr u.1) = _
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      have hn := congrArg Neg.neg h
      simpa [Pi.single_apply, u.2] using hn
    · apply Finset.sum_congr rfl
      intro c hc
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply, abs_neg]
  · let b' : {u : V // u ≠ a} := ⟨b, Ne.symm hab⟩
    refine ⟨-r, (S.colLat P).neg_mem hr, a, some b', ?_, ?_, ?_⟩
    · have h := congrFun habr a
      change st.basis.repr (Submodule.Quotient.mk (-r)) (Sum.inr a) = 1
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      have hn := congrArg Neg.neg h
      simp [hab] at hn ⊢
      exact hn
    · intro u
      have h := congrFun habr u.1
      change st.basis.repr (Submodule.Quotient.mk (-r)) (Sum.inr u.1) = _
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      have hn := congrArg Neg.neg h
      by_cases hub : u.1 = b
      · have hub' : b' = u := Subtype.ext hub.symm
        simp [hub', hub, Ne.symm hab] at hn ⊢
        exact hn
      · have hbu : b' ≠ u := fun h' => hub (congrArg Subtype.val h').symm
        simp [hbu, u.2, hub] at hn ⊢
        exact hn
    · apply Finset.sum_congr rfl
      intro c hc
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply, abs_neg]
end CompressionState
end NUS
