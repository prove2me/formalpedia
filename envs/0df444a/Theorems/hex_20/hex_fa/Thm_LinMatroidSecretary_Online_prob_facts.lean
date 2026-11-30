-- Prove2me | Theorems.hex_20.hex_fa.Thm_LinMatroidSecretary_Online_prob_facts
-- name    : LinMatroidSecretary.Online.prob_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:39.185049+00:00
-- url     : https://prove2.me/theorems/20fa4744-09a9-445d-839a-bf687fe5d1d4
-- title:
--   Arrival-order and fresh-randomness identities for online policies
-- statement:
--   Fix a finite totally ordered ground set $R$ with $|R|=n$, vectors $v:R\to F^d$, and an arbitrary online policy $\pi$ (its outputs $a_t$ are arbitrary real numbers). Probabilities are the exact finite sums of the setting: the arrival order $\sigma$ is uniform over the $n!$ bijections $\{0,\dots,n-1\}\to R$, and a decision vector $b\in\{0,1\}^n$ has weight $\prod_t (b_t\,?\,a_t : 1-a_t)$, where $a_t$ is the policy's acceptance probability at step $t$ (a function of the vectors and comparison pattern of $\sigma_0,\dots,\sigma_t$ and of $b_0,\dots,b_{t-1}$).
--
--   1. For every arrival order $\sigma$ the weights of all decision vectors sum to $1$.
--   2. For every position $t$ and element $e$, $\Pr[\sigma_t=e]=1/n$.
--   3. For $m\le n$ and every $m$-subset $Y\subseteq R$, $\Pr[\{\sigma_0,\dots,\sigma_{m-1}\}=Y]=\dfrac{m!\,(n-m)!}{n!}$.
--   4. (Fresh randomness.) If an event $A$ depends only on $\sigma$ and on $b_0,\dots,b_{t-1}$, and $a_t=c$ on $A$, then
--   $$\Pr[A\wedge b_t=1]=c\,\Pr[A],\qquad \Pr[A\wedge b_t=0]=(1-c)\,\Pr[A].$$
--   5. (Uniform next arrival.) If $|Y|=m<n$, $e\notin Y$, and an event $B$ depends only on $\sigma_0,\dots,\sigma_{m-1}$ and $b_0,\dots,b_{m-1}$, then
--   $$\Pr\bigl[\{\sigma_0,\dots,\sigma_{m-1}\}=Y\wedge\sigma_m=e\wedge B\bigr]=\frac{1}{n-m}\,\Pr\bigl[\{\sigma_0,\dots,\sigma_{m-1}\}=Y\wedge B\bigr].$$
--
--   These are the conditioning steps used in the proof of Lemma 3 (i) and (iv) and in (5): conditional on the first $m$ arrivals, the next arrival is uniform among the remaining elements, and the decision at step $t$ uses fresh randomness.
--
--   **Formalization Note** Conditional probabilities are written as joint-probability identities; "depends only on" is stated as invariance of the event under changes of the arrival order or decisions at later positions.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §2.2 proof of Lemma 3 (PDF pp. 11-12), conditioning steps

import Mathlib
import Definitions.hex_6f.hex_5f.Def_LinMatroidSecretary_Online_Setting

namespace LinMatroidSecretary.Online

/-- Exact finite-sum bookkeeping for an arbitrary online policy under a uniformly random arrival
order (the policy's outputs need not lie in `[0,1]`):
1. for every arrival order the decision-vector weights sum to one;
2. each element arrives at each position with probability `1/n`;
3. the first `m` arrivals form a given `m`-set with probability `m!(n-m)!/n!`;
4. (fresh randomness) if an event `A` depends only on the arrival order and the decisions before
   step `t`, and the acceptance probability at step `t` equals `c` on `A`, then
   `P[A ∧ accept at t] = c·P[A]` and `P[A ∧ reject at t] = (1-c)·P[A]`;
5. (uniform next arrival) if `B` depends only on the first `m` arrivals and decisions, and
   `e ∉ Y` with `|Y| = m < n`, then `P[first m = Y ∧ σ_m = e ∧ B] = P[first m = Y ∧ B]/(n-m)`. -/
theorem prob_facts {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (hR : Fintype.card R = n) (π : Policy n d F) (v : R → Fin d → F) :
    (∀ σ : Fin n ≃ R, ∑ b : Fin n → Bool, runProb π v σ b = 1) ∧
    (∀ (t : Fin n) (e : R), prob π v (fun σ _ => σ t = e) = 1 / (n : ℝ)) ∧
    (∀ m : ℕ, m ≤ n → ∀ Y : Finset R, Y.card = m →
      prob π v (fun σ _ => prefixSet σ m = Y) =
        ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ)) ∧
    (∀ (t : Fin n) (A : (Fin n ≃ R) → (Fin n → Bool) → Prop),
      (∀ σ b b', (∀ s : Fin n, s < t → b s = b' s) → (A σ b ↔ A σ b')) →
      ∀ c : ℝ, (∀ σ b, A σ b → acceptProb π v σ b t = c) →
      prob π v (fun σ b => A σ b ∧ b t = true) = c * prob π v A ∧
      prob π v (fun σ b => A σ b ∧ b t = false) = (1 - c) * prob π v A) ∧
    (∀ (m : ℕ) (hm : m < n) (Y : Finset R), Y.card = m → ∀ e ∉ Y,
      ∀ B : (Fin n ≃ R) → (Fin n → Bool) → Prop,
      (∀ σ σ' b b', (∀ t : Fin n, (t : ℕ) < m → σ t = σ' t ∧ b t = b' t) →
        (B σ b ↔ B σ' b')) →
      prob π v (fun σ b => prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e ∧ B σ b) =
        1 / ((n : ℝ) - m) * prob π v (fun σ b => prefixSet σ m = Y ∧ B σ b)) := by sorry

end LinMatroidSecretary.Online
