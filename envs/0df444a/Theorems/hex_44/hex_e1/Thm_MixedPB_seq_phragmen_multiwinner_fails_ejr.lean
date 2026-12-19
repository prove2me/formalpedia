-- Prove2me | Theorems.hex_44.hex_e1.Thm_MixedPB_seq_phragmen_multiwinner_fails_ejr
-- name    : MixedPB.seq_phragmen_multiwinner_fails_ejr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:57:38.442487+00:00
-- url     : https://prove2.me/theorems/44e1e46d-b89e-5fd2-80c6-81609bf24880
-- title:
--   Sequential Phragmén violates EJR (multiwinner, Brill et al. Example 7)
-- statement:
--   In multiwinner instances, Sequential Phragmén does **not** satisfy classical extended justified representation (EJR), under any tie-breaking.
--
--   There is a multiwinner instance (all costs $1$, committee size $B=12$) on which Sequential Phragmén (budget $B$, initial loads $0$, no pre-selected projects) has an outcome, and every outcome $Q$ admits a $2$-cohesive group none of whose members approves $2$ selected projects. Precisely, there are a voter group $N'$ and $\ell=2$ with
--
--   $$
--   \ell\, n \le |N'|\,B, \qquad \Bigl|\bigcap_{i\in N'}A_i\Bigr|\ge \ell, \qquad |A_i\cap Q|<\ell\ \text{ for all } i\in N' .
--   $$
--
--   The witness is Example 7 of Brill, Freeman, Janson and Lackner (*Phragmén's voting methods and justified representation*). It has candidates $a,b,c_1,\dots,c_{12}$, committee size $k=12$, and $n=24$ voters:
--
--   | voters | ballot |
--   |---|---|
--   | 2 | $\{a,b,c_1\}$ |
--   | 6 | $\{c_1,\dots,c_{12}\}$ |
--   | 2 | $\{a,b,c_2\}$ |
--   | 5 | $\{c_2,\dots,c_{12}\}$ |
--   | 9 | $\{c_3,\dots,c_{12}\}$ |
--
--   Every run of Sequential Phragmén elects $\{c_1,\dots,c_{12}\}$. The four voters approving $a$ and $b$ form a group with $|N'|=4=2\cdot\frac{24}{12}$ and two common candidates $a,b$, yet each of them approves only one elected candidate.
--
--   This complements the [PJR guarantee of Sequential Phragmén in multiwinner instances](p2m:theorem/dcfd9baf-e98b-51af-9796-a43d3fa1532f) and the [EJR guarantee of MES](p2m:theorem/8ef5756f-48d4-5680-8729-555495efb00c). It is the multiwinner counterpart of [Sequential Phragmén failing EJR+ up to any project](p2m:theorem/fa0cec6c-6230-513c-ac7d-f66d294d900e), the property the paper's Section 6.4 notes this rule lacks.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 and Appendix E (Sequential Phragmen), Section 7.1 (multiwinner); counterexample: Brill, Freeman, Janson, Lackner, Phragmen's voting methods and justified representation, arXiv 2102.12305v2, Section 6.2, Example 7 (k=12, n=24)

import Theorems.hex_7e.hex_98.Thm_MixedPB_seq_phragmen_adapted_eq_original_without_preselection
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_multiwinner_fails_ejr :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 12 ∧
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q →
        ∃ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ ∧ (ℓ : ℝ) * n ≤ N'.card * I.budget ∧
          ℓ ≤ (commonApproved I N').card ∧ ∀ i ∈ N', (I.approvals i ∩ Q).card < ℓ := by sorry

end MixedPB
