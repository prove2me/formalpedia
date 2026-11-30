-- Prove2me | solution 1 for AgnosticTNS.Aux.SH1.path3_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:09.075704+00:00
-- url     : https://prove2.me/submissions/36de16cf-5e51-4394-a669-0ffe143b6fac

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Theorems.hex_0f.hex_58.Thm_AgnosticTNS_Aux_L511_lemma_5_11
import Theorems.hex_69.hex_86.Thm_AgnosticTNS_Aux_L511S_lemma_5_11_sharp
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.SH1pf

theorem e01 : s((0 : Fin 3), 1) ∈ (SimpleGraph.pathGraph 3).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide

theorem e12 : s((1 : Fin 3), 2) ∈ (SimpleGraph.pathGraph 3).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide

theorem edges_sub : (SimpleGraph.pathGraph 3).edgeFinset ⊆ {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]

theorem card_le : (SimpleGraph.pathGraph 3).edgeFinset.card ≤ 2 :=
  le_trans (Finset.card_le_card edges_sub) (Finset.card_le_two)

end AgnosticTNS.Aux.SH1pf

open AgnosticTNS.Aux.SH1pf in
theorem solution :
    cc (SimpleGraph.pathGraph 3) = 1 ∧ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} = 1 ∧
    sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} = 2 * cc (SimpleGraph.pathGraph 3) - 1 := by
  have hG : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.pathGraph_connected 2
  have hmem : 1 ∈ {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} := by
    refine ⟨Unit, inferInstance, ⊥, fun _ => (SimpleGraph.pathGraph 3).edgeFinset, SimpleGraph.IsTree.of_subsingleton,
      fun _ => le_rfl, fun e he => ⟨(), he⟩, fun e₁ h₁ e₂ h₂ _ => ⟨(), h₁, h₂⟩, ?_, fun _ => card_le⟩
    intro e he
    have : {i : Unit | e ∈ (SimpleGraph.pathGraph 3).edgeFinset} = Set.univ := by ext; simpa using he
    rw [this]
    have : Nonempty (Set.univ : Set Unit) := ⟨⟨(), trivial⟩⟩
    exact SimpleGraph.Connected.mk (fun _ _ => SimpleGraph.Reachable.of_subsingleton)
  have h1 : sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ≤ 1 := Nat.sInf_le hmem
  have h2 : 1 ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} := by
    apply le_csInf ⟨1, hmem⟩
    rintro k ⟨ι, inst, T, B, -, -, -, hadj, -, hw⟩
    by_contra hk
    push Not at hk
    obtain ⟨i, hi1, hi2⟩ := hadj _ e01 _ e12 ⟨1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    have hne : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2) := by decide
    have := Finset.card_le_card (show ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset _) ⊆ B i by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hi1
      · rw [Finset.mem_singleton.1 hx]; exact hi2)
    rw [Finset.card_pair hne] at this
    have := hw i
    omega
  have htw : sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin 3))),
      T.IsTree ∧ (∀ i, B i ⊆ (SimpleGraph.pathGraph 3).edgeFinset) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ (SimpleGraph.pathGraph 3).edgeFinset, ∀ e₂ ∈ (SimpleGraph.pathGraph 3).edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ (SimpleGraph.pathGraph 3).edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} = 1 := le_antisymm h1 h2
  have hcc1 := (AgnosticTNS.Aux.L511.lemma_5_11 (SimpleGraph.pathGraph 3) hG).1
  have hcc2 := (AgnosticTNS.Aux.L511S.lemma_5_11_sharp (SimpleGraph.pathGraph 3) hG).2
  rw [htw] at hcc1 hcc2
  have hcc : cc (SimpleGraph.pathGraph 3) = 1 := by omega
  refine ⟨hcc, htw, ?_⟩
  rw [htw, hcc]
