-- Prove2me | Theorems.hex_42.hex_11.Thm_AffineStorage_Ruin_basis_shift_valid
-- name    : AffineStorage.Ruin.basis_shift_valid
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T05:19:05.58036+00:00
-- url     : https://prove2.me/theorems/4211c7b1-b8b6-59a9-b42f-906ae6a62c92
-- title:
--   Validity of the one-step-shifted primitive basis $B^{\mathrm{sh}}_k=(P_k,\,Z_{k.1,\,k.2+1})$: $B^{\mathrm{sh}}$ inherits `IsValid P` — regeneration ingredient for the ruin-function first-step analysis
-- statement:
--   Let $(\Omega,\mathcal{F},\mathbb{P})$ be a probability space carrying the primitives of the
--   affine storage / insurance risk model of Boxma–Mandjes (2021): a family
--   $Z : (\mathrm{Fin}\,4\times\mathbb{N}) \to \Omega \to \mathbb{R}$, where $Z_{0,n}$ are the
--   inter-arrival times of the upward jumps (rate $\lambda_+$), $Z_{1,n}$ those of the claims
--   (rate $\lambda_-$), $Z_{2,n}\sim\mathrm{Exp}(\mu)$ the upward jump sizes and $Z_{3,n}$ the claim
--   sizes with density $d$. Write $\mathrm{IsValid}(B,P)$ for the conjunction: $\mathbb{P}$ is a
--   probability measure; every $Z_k$ is measurable; the family is independent; and the four marginal
--   laws hold ($Z_{0,n}\sim\mathrm{Exp}(\lambda_+)$, $Z_{1,n}\sim\mathrm{Exp}(\lambda_-)$,
--   $Z_{2,n}\sim\mathrm{Exp}(\mu)$, $Z_{3,n}\sim d\cdot\mathrm{Leb}$).
--
--   **Statement.** The one-step-shifted basis
--   $$B^{\mathrm{sh}}_k := \big(\mathbb{P},\; Z_{k.1,\;k.2+1}\big)$$
--   — same probability measure, primitive family re-indexed by dropping the first element of each
--   stream — again satisfies $\mathrm{IsValid}(B^{\mathrm{sh}},P)$, given $\mathrm{IsValid}(B,P)$.
--
--   **Why it holds.** The measure is unchanged; measurability is inherited pointwise; independence is
--   preserved under the injective re-indexing $k\mapsto(k.1,k.2+1)$; and each marginal law is inherited
--   by evaluating the original law hypotheses at index $n+1$. No additional hypothesis on the model is
--   needed — in particular the shift does NOT require the inter-arrivals to be positive (a null-set
--   issue handled separately in the path arguments).
--
--   **Role in the reduction.** This is the G5 fragment of the first-step (renewal) decomposition of
--   the ruin function $\varrho$: after the first event of the two independent Poisson streams, the
--   residual process is driven by exactly the shifted primitives $Z_{i,n}$, $n\ge 1$, started from the
--   post-event level; the validity of $B^{\mathrm{sh}}$ is what allows the continuation branches to be
--   expressed through the ruin function $\varrho^{\mathrm{sh}}$ of the shifted basis (child
--   `AffineStorage.Ruin.rho_first_step_identity`, id `f5f8ca8a-c30c-5c84-9575-ee8c231dd56a`). Banking
--   it as a separate child lets every downstream proof import it instead of re-inlining the argument.
--
--   ## Formalization Note
--   All identifiers come from `Definitions.Def_AffineStorage_Ruin_Model` (`Params`, `Basis`, `Basis.mk`,
--   `Basis.IsValid`, `Basis.Z`) plus Mathlib. The Lean proof uses `iIndepFun.precomp` with the shift
--   map supplied explicitly (`g := fun k : Fin 4 × ℕ => (k.1, k.2 + 1)`); the four marginal conjuncts
--   close by evaluating the corresponding hypotheses of `hB` at `n+1`. Axiom profile of the complete
--   local proof: `[propext, Classical.choice, Quot.sound]`.
-- source:
--   Boxma & Mandjes (2021), Affine storage and insurance risk models, Math. Oper. Res. 46(4), §2.2 p. 1285 — G5 fragment (shifted-basis validity) of the first-step renewal analysis reducing AffineStorage.Ruin.lemma_1

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model

namespace AffineStorage.Ruin

theorem basis_shift_valid (P : Params) {Ω : Type*} [MeasurableSpace Ω] (B : Basis Ω)
    (hB : B.IsValid P) :
    (Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))).IsValid P := by sorry

end AffineStorage.Ruin
