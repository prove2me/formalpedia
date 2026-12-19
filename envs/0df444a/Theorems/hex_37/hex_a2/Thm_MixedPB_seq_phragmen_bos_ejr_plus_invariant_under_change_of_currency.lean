-- Prove2me | Theorems.hex_37.hex_a2.Thm_MixedPB_seq_phragmen_bos_ejr_plus_invariant_under_change_of_currency
-- name    : MixedPB.seq_phragmen_bos_ejr_plus_invariant_under_change_of_currency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:46:38.932488+00:00
-- url     : https://prove2.me/theorems/37a2bbfd-bd6c-57b7-8a0f-cbeb769153e4
-- title:
--   Sequential Phragmén, BOS and EJR+ are invariant under a change of currency
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters and projects with the same approval ballots and costs $c'(p)=s\,c(p)$ for a common factor $s>0$ (a change of currency). Fix a budget $B$, a pre-selected set $P_0$ and a set $T$. Then:
--
--   1. **Sequential Phragmén** (adapted, Appendix E): for all initial loads $(\pi_i)$, $T$ is an outcome on $I'$ with budget $sB$ and initial loads $(s\pi_i)$ iff it is an outcome on $I$ with budget $B$ and loads $(\pi_i)$;
--   2. **BOS** (Appendix E): for all initial voter budgets $(b_i)$, $T$ is an outcome on $I'$ with budget $sB$ and voter budgets $(s b_i)$ iff it is an outcome on $I$ with budget $B$ and budgets $(b_i)$;
--   3. **EJR+** (Definition 3): if moreover the instance budgets satisfy $B'=sB_I$, then for every $\alpha$, $T$ satisfies $\alpha$-budget EJR+ up to any project in $I'$ iff it does in $I$.
--
--   The equivalences hold for every tie-breaking. Measuring all money in another currency changes none of these rules or axioms. For Sequential Phragmén every load and every purchase time is multiplied by $s$; for BOS every voter budget is multiplied by $s$, while the parameters $(\alpha,\rho)$ are unchanged.
--
--   **Formalization Note** The instances are related by `I'.approvals = I.approvals` and `∀ p, I'.cost p = s * I.cost p`. Outcomes are `IsSeqPhragmenOutcome` and `IsBOSOutcome` with explicit budgets and initial loads/budgets; EJR+ is `EJRPlus`, which uses the instance budget.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (adapted Sequential Phragmén; BOS) and Definition 3 (alpha-budget EJR+ up to any project).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

namespace MixedPB

theorem seq_phragmen_bos_ejr_plus_invariant_under_change_of_currency {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I' (s * B) (fun i => s * π i) P₀ T ↔
      IsSeqPhragmenOutcome I B π P₀ T) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I' (s * B) (fun i => s * b i) P₀ T ↔
      IsBOSOutcome I B b P₀ T) ∧
    (I'.budget = s * I.budget → ∀ α : ℝ, EJRPlus I' α T ↔ EJRPlus I α T) := by sorry

end MixedPB
