-- Prove2me | solution 1 for NUS.CompressionState.exists_pivot_of_unitGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:09.946067+00:00
-- url     : https://prove2.me/submissions/714222e2-0889-4a90-9fa9-90c4a3a25e21

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_12.hex_46.Thm_NUS_CompressionState_exists_row_of_unitGraph_adj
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
    (st : CompressionState S P C V) {R : ℤ} (v : V) (y : Option V)
    (hvy : (st.unitGraph R).Adj (some v) y) :
    ∃ (r : Fin n → ℤ) (_hr : r ∈ S.colLat P)
        (parent : Option {u : V // u ≠ v}),
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v) = 1 ∧
      (∀ u : {u : V // u ≠ v},
        st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) =
          if parent = some u then -1 else 0) ∧
      Option.map Subtype.val parent = y ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R := by
  classical
  obtain ⟨q, hq, hqR, hedge⟩ := st.exists_row_of_unitGraph_adj hvy
  rcases y with _ | w
  · refine ⟨-q, (S.colLat P).neg_mem hq, none, ?_, ?_, rfl, ?_⟩
    · have h := congrFun hedge v
      change st.basis.repr (Submodule.Quotient.mk (-q)) (Sum.inr v) = 1
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      simpa [CompressionState.IsEdgeRow, Pi.single_apply] using congrArg Neg.neg h
    · intro u
      have h := congrFun hedge u.1
      change st.basis.repr (Submodule.Quotient.mk (-q)) (Sum.inr u.1) = _
      rw [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply]
      have hn := congrArg Neg.neg h
      simpa [CompressionState.IsEdgeRow, Pi.single_apply, u.2] using hn
    · simpa only [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply,
        abs_neg] using hqR
  · have hvw : v ≠ w := by
      intro e
      subst w
      exact hvy.ne rfl
    let w' : {u : V // u ≠ v} := ⟨w, Ne.symm hvw⟩
    refine ⟨q, hq, some w', ?_, ?_, rfl, hqR⟩
    · have h := congrFun hedge v
      simpa [CompressionState.IsEdgeRow, Pi.single_apply, hvw] using h
    · intro u
      have h := congrFun hedge u.1
      by_cases huw : u.1 = w
      · have huw' : u = w' := Subtype.ext huw
        subst u
        simpa [CompressionState.IsEdgeRow, Pi.single_apply, hvw, w'] using h
      · have hune : some w' ≠ some u := by
          intro e
          exact huw (congrArg Subtype.val (Option.some.inj e)).symm
        simpa [CompressionState.IsEdgeRow, Pi.single_apply, u.2, huw, hune] using h
end CompressionState
end NUS
