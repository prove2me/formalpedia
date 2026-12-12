-- Prove2me | Theorems.hex_45.hex_0c.Thm_MindUploadLiterature_Validation_overlap_optimum
-- name    : MindUploadLiterature.Validation.overlap_optimum
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:12:38.285773+00:00
-- url     : https://prove2.me/theorems/450c646e-6462-5745-b80c-627137f16020
-- title:
--   MLF02-G1 Attainable accuracy bound determined by participant overlap
-- statement:
--   Give the participant set $\{0,\ldots,n-1\}$ nonnegative evaluation weights $q_u$ summing to $1$. If every participant's predictor depends only on the labels of the training set $T$, the weighted accuracy averaged over all label assignments is at most $1/2+(1/2)\sum_{u\in T}q_u$. The memorizing predictor attains the same bound exactly. For $n=0$ the weight normalization condition cannot be satisfied. This is not a formula for actual accuracy or AUC on biosignal data.
-- source:
--   追加定式化 MLF02。動機：Pandilova et al. (2026), Participant identity and evaluation leakage in EEG-based emotion recognition, §6.3–6.4, pp.16–19, https://doi.org/10.3389/fninf.2026.1953177 。独立公平な被験者ラベルを用いる有限モデルは今回追加した仕様です。

import Definitions.hex_26.hex_2c.Def_MLF_Validation
open scoped BigOperators

namespace MindUploadLiterature.Validation
theorem overlap_optimum (n : ℕ) (T : Finset (Fin n)) (q : Fin n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (hsum : ∑ u, q u = 1)
    (p : Fin n → (Fin n → Bool) → Bool) (hp : ∀ u, DependsOn T (p u)) :
    (∑ u, q u * Accuracy (p u) u) ≤ (1 / 2 : ℝ) + (∑ u ∈ T, q u) / 2 ∧
    (∑ u, q u * Accuracy (Memorize T u) u) = (1 / 2 : ℝ) + (∑ u ∈ T, q u) / 2 := by sorry
end MindUploadLiterature.Validation
