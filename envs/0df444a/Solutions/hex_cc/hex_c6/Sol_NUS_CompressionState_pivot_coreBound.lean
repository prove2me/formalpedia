-- Prove2me | solution 1 for NUS.CompressionState.pivot_coreBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:43:38.214256+00:00
-- url     : https://prove2.me/submissions/dae76c3e-e28d-4408-a921-07704a658a25

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_d0.hex_5b.Thm_NUS_CompressionState_pivot_core_coord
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
theorem _root_.solution {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0)
    {M R : ℤ} (hM : st.CoreBound M)
    (hR : ∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)| ≤ R) :
    (st.pivot r hr v parent hy hlive).CoreBound (M + R) := by
  classical
  intro a
  simp_rw [st.pivot_core_coord r hr v parent hy hlive]
  calc
    ∑ c : C,
        |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c) -
          (if st.blocks.owner a = some v then 1 else 0) *
            st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|
      ≤ ∑ c : C,
          (|st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)| +
           |(if st.blocks.owner a = some v then 1 else 0) *
             st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) := by
        apply Finset.sum_le_sum
        intro c hc
        exact abs_sub _ _
    _ ≤ (∑ c : C,
          |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)|) +
        ∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)| := by
          rw [Finset.sum_add_distrib]
          apply add_le_add (le_refl _)
          · apply Finset.sum_le_sum
            intro c hc
            by_cases h : st.blocks.owner a = some v <;> simp [h]
    _ ≤ M + R := add_le_add (hM a) hR
end CompressionState
end NUS
