-- Prove2me | Theorems.hex_02.hex_47.Thm_MindUpload_StratifiedAudit_exactStratifiedAuditMode
-- name    : MindUpload.StratifiedAudit.exactStratifiedAuditMode
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T18:49:20.599146+00:00
-- url     : https://prove2.me/theorems/024732e2-138a-5b3d-97e7-314cd0c9cf0a
-- title:
--   Exact worst-case allocation of unseen errors in a two-stratum audit
-- statement:
--   OpenRI discusses checking detection performance, including missed issues. In a synthetic follow-up, a manual audit independently selects fixed-size uniform samples without replacement from two strata of sizes $N_1,N_2$, taking $s_i\le N_i$ records from stratum $i$. There are exactly $K\le N_1+N_2$ erroneous records, but their distribution is unknown. If $k$ are in stratum 1, the physically possible range is $\max(0,K-N_2)\le k\le\min(K,N_1)$. The count of sample pairs that miss all errors is
--   $$
--   M(k)=\binom{N_1-k}{s_1}\binom{N_2-(K-k)}{s_2}.
--   $$
--   The miss probability divides this by $\binom{N_1}{s_1}\binom{N_2}{s_2}$, which is positive and independent of $k$.
--
--   Prove three statements. First, the count is positive exactly on $L\le k\le U$, where $L=\max(0,K-(N_2-s_2))$ and $U=\min(K,N_1-s_1)$. Second, for $L\le k<U$, define $A(k)=s_2(N_1-k)$ and $C(k)=s_1(N_2-(K-k)+1)$. Show that $M(k)\le M(k+1)$ iff $C(k)\le A(k)$, and $M(k+1)\le M(k)$ iff $A(k)\le C(k)$. Third, among allocations of positive count, $k$ is a global maximizer over all physically possible allocations iff both adjacent comparisons favor $k$: $k=L$ or $C(k-1)\le A(k-1)$, and $k=U$ or $A(k)\le C(k)$. This also covers ties. If the positive interval is empty, every feasible allocation has miss probability zero.
--
--   The fixed error count and sampling assumptions define this finite-population exercise. It neither estimates the prevalence of errors nor assumes that any particular manuscript or audit tool has these rates.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Nat.Choose.Basic

namespace MindUpload.StratifiedAudit

theorem exactStratifiedAuditMode (N₁ N₂ s₁ s₂ K : ℕ)
    (hs₁ : s₁ ≤ N₁) (hs₂ : s₂ ≤ N₂) (hK : K ≤ N₁ + N₂) :
    let L := K - (N₂ - s₂)
    let U := min K (N₁ - s₁)
    let M : ℕ → ℕ := fun k => (N₁-k).choose s₁ * (N₂-(K-k)).choose s₂
    let A : ℕ → ℕ := fun k => s₂ * (N₁ - k)
    let C : ℕ → ℕ := fun k => s₁ * (N₂ - (K-k) + 1)
    (∀ k, K - N₂ ≤ k → k ≤ min K N₁ → (0 < M k ↔ L ≤ k ∧ k ≤ U)) ∧
    (∀ k, L ≤ k → k < U →
      (M k ≤ M (k+1) ↔ C k ≤ A k) ∧ (M (k+1) ≤ M k ↔ A k ≤ C k)) ∧
    (∀ k, L ≤ k → k ≤ U →
      ((∀ j, K-N₂ ≤ j → j ≤ min K N₁ → M j ≤ M k) ↔
        (k = L ∨ C (k-1) ≤ A (k-1)) ∧ (k = U ∨ A k ≤ C k))) := by sorry

end MindUpload.StratifiedAudit
