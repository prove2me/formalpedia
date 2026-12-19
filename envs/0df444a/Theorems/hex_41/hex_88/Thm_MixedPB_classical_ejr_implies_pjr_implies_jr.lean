-- Prove2me | Theorems.hex_41.hex_88.Thm_MixedPB_classical_ejr_implies_pjr_implies_jr
-- name    : MixedPB.classical_ejr_implies_pjr_implies_jr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:16.59087+00:00
-- url     : https://prove2.me/theorems/4188bd70-bfe7-5edf-b4ec-ddcc645393bc
-- title:
--   Classical EJR implies PJR implies JR
-- statement:
--   The classical committee-voting axioms form a chain: EJR implies PJR, and PJR implies JR.
--
--   Let $I$ be an approval-based instance with $n$ voters and budget $B$ (in the multiwinner setting of Section 7.1, $B=k$ is the committee size), and let $W$ be a set of projects. For an integer $\ell\ge1$, call a group $N'\subseteq N$ **$\ell$-cohesive** if $\ell\,n\le|N'|\,B$ and $\bigl|\bigcap_{i\in N'}A_i\bigr|\ge\ell$. Consider the three properties:
--
--   - **EJR:** every $\ell$-cohesive group contains a voter $i$ with $|A_i\cap W|\ge\ell$;
--   - **PJR:** every $\ell$-cohesive group $N'$ satisfies $\bigl|W\cap\bigcup_{i\in N'}A_i\bigr|\ge\ell$;
--   - **JR:** every group $N'$ with $n\le|N'|\,B$ and a common approved project contains a voter $i$ with $A_i\cap W\neq\emptyset$.
--
--   Then
--
--   $$
--   \text{EJR}\;\Longrightarrow\;\text{PJR}\;\Longrightarrow\;\text{JR}.
--   $$
--
--   These are the standard relations between the axioms of Aziz et al. (2017) and Sánchez-Fernández et al. (2017). They place the classical-form multiwinner results on this platform in one hierarchy: [MES satisfies EJR](p2m:theorem/8ef5756f-48d4-5680-8729-555495efb00c), [Sequential Phragmén satisfies PJR](p2m:theorem/dcfd9baf-e98b-51af-9796-a43d3fa1532f), [GreedyCC satisfies JR](p2m:theorem/f1531b94-9c54-5adb-a1f3-69335246bdd5) but [not PJR](p2m:theorem/faf5fb97-7820-5c1e-bc18-dbe9f410124d), and [Greedy violates JR](p2m:theorem/5d52910a-8eac-5587-9f4b-fcf9d629f16c).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting) and Figure 7 (EJR variant implications); classical axioms from Aziz et al. 2017 and Sanchez-Fernandez et al. 2017

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem classical_ejr_implies_pjr_implies_jr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (W : Finset P) :
    ((∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) →
      (∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card →
          ℓ ≤ (W.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card)) ∧
    ((∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card →
          ℓ ≤ (W.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card) →
      (∀ N' : Finset (Fin n), (n : ℝ) ≤ N'.card * I.budget →
        (commonApproved I N').Nonempty → ∃ i ∈ N', (I.approvals i ∩ W).Nonempty)) := by sorry

end MixedPB
