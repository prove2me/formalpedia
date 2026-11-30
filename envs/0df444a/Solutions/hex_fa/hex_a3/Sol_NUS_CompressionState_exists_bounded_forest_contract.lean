-- Prove2me | solution 1 for NUS.CompressionState.exists_bounded_forest_contract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:47:16.000605+00:00
-- url     : https://prove2.me/submissions/37c58708-8609-451b-81dd-f7919073319e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_99.hex_0d.Thm_NUS_CompressionState_exists_forestPivotPlan
import Theorems.hex_a7.hex_7c.Thm_NUS_ForestPivotPlan_contract_coreBound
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
    (st : CompressionState S P C V) {M R : ℤ} (hM : st.CoreBound M)
    (hR : 0 ≤ R) (f : ℕ)
    (hf : (st.isolatedLive R).card ≤ f) :
    ∃ plan : ForestPivotPlan st R,
      2 * Fintype.card plan.Roots ≤ Fintype.card V + f ∧
      plan.contract.CoreBound (M + 3 * R) := by
  classical
  letI : DecidableRel (st.unitGraph R).Adj := Classical.decRel _
  have hf' : (Finset.univ.filter fun v : V =>
      ∀ w, ¬(st.unitGraph R).Adj (some v) w).card ≤ f := by
    simpa [CompressionState.isolatedLive] using hf
  obtain ⟨F, hFG, hacyc, hcount, plan, hroots⟩ :=
    st.exists_forestPivotPlan R f hf'
  exact ⟨plan, hroots, plan.contract_coreBound hM hR⟩
end CompressionState
end NUS
