-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:34.883776+00:00
-- url     : https://prove2.me/submissions/862069dd-0961-4013-ac48-ac3fd352d157

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_10.hex_f3.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_evalFrom_none
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (σ : List Bool) (w : List Bool) (k : Fin (σ.length + 1)) :
    (singleDFA σ).evalFrom (some k) w =
      if h : w <+: List.drop (k : ℕ) σ
      then some ⟨(k : ℕ) + w.length, by
        have hlen := h.length_le
        rw [List.length_drop] at hlen
        have := k.isLt
        omega⟩
      else none := by
  induction w generalizing k with
  | nil =>
    rw [DFA.evalFrom_nil, dif_pos List.nil_prefix]
    simp
  | cons b w ih =>
    rw [DFA.evalFrom_cons]
    show (singleDFA σ).evalFrom ((singleDFA σ).step (some k) b) w = _
    by_cases hk : (k : ℕ) < σ.length
    · have hdrop : List.drop (k : ℕ) σ = σ.get ⟨k, hk⟩ :: List.drop ((k : ℕ) + 1) σ := by
        rw [List.get_eq_getElem]; exact List.drop_eq_getElem_cons hk
      have hcondiff : ((b :: w) <+: List.drop (k : ℕ) σ) ↔ (b = σ.get ⟨k, hk⟩ ∧ w <+: List.drop ((k : ℕ) + 1) σ) := by
        rw [hdrop, List.cons_prefix_cons]
      by_cases hchar : σ.get ⟨k, hk⟩ = b
      · have hstep : (singleDFA σ).step (some k) b = some ⟨(k : ℕ) + 1, by omega⟩ := by
          simp only [singleDFA, Option.bind_some, dif_pos hk, if_pos hchar]
        rw [hstep, ih ⟨(k : ℕ) + 1, by omega⟩]
        by_cases hpre : w <+: List.drop ((k : ℕ) + 1) σ
        · rw [dif_pos hpre, dif_pos (hcondiff.mpr ⟨hchar.symm, hpre⟩)]
          congr 1
          apply Fin.ext
          simp only [List.length_cons]
          omega
        · rw [dif_neg hpre, dif_neg (fun hc => hpre (hcondiff.mp hc).2)]
      · have hstep : (singleDFA σ).step (some k) b = none := by
          simp only [singleDFA, Option.bind_some, dif_pos hk, if_neg hchar]
        rw [hstep, singleDFA_evalFrom_none, dif_neg]
        intro hc
        exact hchar (hcondiff.mp hc).1.symm
    · have hstep : (singleDFA σ).step (some k) b = none := by
        simp only [singleDFA, Option.bind_some, dif_neg hk]
      rw [hstep, singleDFA_evalFrom_none, dif_neg]
      have hd : List.drop (k : ℕ) σ = [] := by
        rw [List.drop_eq_nil_iff]; have := k.isLt; omega
      rw [hd]; exact (by simp : ¬ (b :: w) <+: [])
end Scott1980.Neighborhood.Exercise722
