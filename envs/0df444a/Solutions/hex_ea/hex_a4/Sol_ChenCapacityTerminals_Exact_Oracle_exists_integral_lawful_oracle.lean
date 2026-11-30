-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.exists_integral_lawful_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:57:46.240816+00:00
-- url     : https://prove2.me/submissions/27101e82-8717-410f-8b43-2365da1f706b

import Theorems.hex_0d.hex_1c.Thm_ChenCapacityTerminals_Exact_Oracle_integral_flow_cut_answer
import Theorems.hex_04.hex_ba.Thm_ChenCapacityTerminals_Exact_exists_lawfulExactOracle

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTIntOracle

lemma fca_congr (G : Network) (s t : ℕ) (f f' : ℕ → ℝ) (X : Finset ℕ)
    (hf : ∀ i < G.arcs.length, f' i = f i) (h : FlowCutAnswer G s t f X) :
    FlowCutAnswer G s t f' X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hdiv : ∀ v, divergence G f' v = divergence G f v := by
    intro v
    unfold divergence
    apply sum_congr rfl
    intro i _
    rw [hf i i.2]
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro i hi; rw [hf i hi]; exact h6 i hi
  · intro v hv hvs hvt; rw [hdiv]; exact h7 v hv hvs hvt
  · rw [hdiv]; exact h8

end CCTIntOracle

open CCTIntOracle in
theorem solution :
    -- some lawful exact oracle returns integral flows on every loopless integer-capacity query
    ∃ O : ExactQuery → ExactAnswer, LawfulExactOracle O ∧
      ∀ Q : ExactQuery, Q.Valid → (∀ e ∈ Q.graph.arcs, e.tail ≠ e.head) →
        (∀ e ∈ Q.graph.arcs, ∃ n : ℤ, e.capacity = n) →
        ∀ y ∈ (O Q).flow, ∃ n : ℤ, y = n := by
  classical
  obtain ⟨O0, hO0⟩ := exists_lawfulExactOracle
  let good : ExactQuery → Prop := fun Q => Q.Valid ∧ (∀ e ∈ Q.graph.arcs, e.tail ≠ e.head) ∧
    (∀ e ∈ Q.graph.arcs, ∃ n : ℤ, e.capacity = n)
  have key : ∀ Q, good Q → ∃ (flow : ℕ → ℝ) (X : Finset ℕ),
      FlowCutAnswer Q.graph Q.source Q.sink flow X ∧ ∀ i, ∃ n : ℤ, flow i = n := by
    rintro Q ⟨⟨hV, hs, ht, hst⟩, hl, hZ⟩
    obtain ⟨flow, X, hF, -, hI⟩ :=
      Oracle.integral_flow_cut_answer Q.graph hV hl hZ Q.source Q.sink hs ht hst
    exact ⟨flow, X, hF, hI⟩
  let O : ExactQuery → ExactAnswer := fun Q =>
    if h : good Q then
      ⟨List.ofFn fun i : Fin Q.graph.arcs.length => (key Q h).choose i,
        (key Q h).choose_spec.choose⟩
    else O0 Q
  refine ⟨O, ?_, ?_⟩
  · intro Q hQ
    by_cases h : good Q
    · simp only [O, dif_pos h]
      refine ⟨by simp, ?_⟩
      apply fca_congr _ _ _ (key Q h).choose
      · intro i hi
        simp [List.getD_eq_getElem _ _ (by simpa using hi), hi]
      · exact (key Q h).choose_spec.choose_spec.1
    · simp only [O, dif_neg h]
      exact hO0 Q hQ
  · intro Q hQ hl hZ y hy
    have h : good Q := ⟨hQ, hl, hZ⟩
    simp only [O, dif_pos h, List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    exact (key Q h).choose_spec.choose_spec.2 i
