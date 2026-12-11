-- Prove2me | Theorems.hex_46.hex_23.Thm_TaoFinitaryISP_lemma3_ii
-- name    : TaoFinitaryISP.lemma3_ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:05:22.782884+00:00
-- url     : https://prove2.me/theorems/46231a12-2e6c-5495-b275-1f389fc3c8d3
-- title:
--   Lemma 3 (ii): compactness of $F$-tight contractions
-- statement:
--   If $F$ is a growth function and $T_1,T_2,\dots$ are $F$-tight contractions of $\ell^2(\mathbf N)$, then a subsequence converges in the strong operator topology, together with the adjoints, to an $F$-tight contraction $T$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Lemma 3 (ii)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem lemma3_ii (F : ℕ → ℕ) (hF : IsGrowthFunction F) (Ts : ℕ → (L2 →L[ℂ] L2))
    (hTs : ∀ k, ‖Ts k‖ ≤ 1 ∧ IsFTight F (coeff (Ts k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ IsFTight F (coeff T) ∧
      (∀ x : L2, Filter.Tendsto (fun k => Ts (φ k) x) Filter.atTop (nhds (T x))) ∧
      (∀ x : L2, Filter.Tendsto (fun k => ContinuousLinearMap.adjoint (Ts (φ k)) x) Filter.atTop
        (nhds (ContinuousLinearMap.adjoint T x))) := by sorry

end TaoFinitaryISP
