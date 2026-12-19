-- Prove2me | Theorems.hex_40.hex_6b.Thm_MixedPB_efficiency_ejr_variants_and_original_phragmen_neutral
-- name    : MixedPB.efficiency_ejr_variants_and_original_phragmen_neutral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:18:36.176145+00:00
-- url     : https://prove2.me/theorems/406b9fb8-723c-50e3-8dd6-2faf42243742
-- title:
--   Efficiency, EJR variants and original Sequential Phragmén are neutral
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters $N=\{1,\dots,n\}$ and the same project set $P$, related by a relabeling of the projects. That is, there is a bijection $\sigma:P\to P$ with $A'_i=\sigma(A_i)$ for every voter $i$ and $c'(\sigma(p))=c(p)$ for every project $p$. Let $T\subseteq P$ be a set of projects. Then:
--
--   1. for every budget $B$, if $T$ is efficient up to one project for $(I,B)$ (Definition 2), then $\sigma(T)$ is efficient up to one project for $(I',B)$;
--   2. if the original Sequential Phragmén rule of Appendix E, run on $I$ with limit $B$ from loads $(\ell_i)$ and pre-selection $P_0$, can end with final loads $(\ell^f_i)$ and outcome $T$, then on $I'$ it can end with the same final loads and outcome $\sigma(T)$, starting from $\sigma(P_0)$;
--   3. if the instances have the same total budget, $B(I')=B(I)$, then for every $\alpha$ and every $k\in\mathbb N$ the following hold whenever $T$ satisfies the property on $I$:
--      - $\alpha$-budget EJR+ up to any $k$ projects (Definition 8) holds for $\sigma(T)$ on $I'$;
--      - $\alpha$-budget EJR (Definition 13) holds for $\sigma(T)$ on $I'$;
--      - $\alpha$-budget EJR up to one project (Definition 14) holds for $\sigma(T)$ on $I'$;
--      - $\alpha$-budget EJR up to $k$ projects (Definition 15) holds for $\sigma(T)$ on $I'$.
--
--   So all the efficiency and proportionality axioms of the paper, and the original Sequential Phragmén rule, are **neutral**: they depend on a project only through its supporters and its cost, never through its name. Applying the statement to $\sigma^{-1}$ gives the converse implications.
--
--   **Formalization Note** The relabeling is `σ : P ≃ P` with `I'.approvals i = (I.approvals i).map σ.toEmbedding` and `I'.cost (σ p) = I.cost p`. The properties are `EfficientUpToOne`, `EJRPlusK`, `EJR`, `EJR1` and `EJRk`, and the rule is the run relation `SeqPhragmenOrigRun`. Each statement holds for every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 2 (efficiency up to one project), Definition 8 (EJR+ up to k), Definitions 12-15 (EJR variants), Appendix E (original Sequential Phragmén).

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

namespace MixedPB

theorem efficiency_ejr_variants_and_original_phragmen_neutral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I B T → EfficientUpToOne I' B (T.map σ.toEmbedding)) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P), SeqPhragmenOrigRun I B ℓ P₀ ℓf T →
      SeqPhragmenOrigRun I' B ℓ (P₀.map σ.toEmbedding) ℓf (T.map σ.toEmbedding)) ∧
    (I'.budget = I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I α k T → EJRPlusK I' α k (T.map σ.toEmbedding)) ∧
      (EJR I α T → EJR I' α (T.map σ.toEmbedding)) ∧
      (EJR1 I α T → EJR1 I' α (T.map σ.toEmbedding)) ∧
      (EJRk I α k T → EJRk I' α k (T.map σ.toEmbedding))) := by sorry

end MixedPB
