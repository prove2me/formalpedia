-- Prove2me | Theorems.hex_2f.hex_88.Thm_ConstructiveBundling_lemma_3
-- name    : ConstructiveBundling.lemma_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:47.363927+00:00
-- url     : https://prove2.me/theorems/2f8849fb-9b69-52c7-a5b3-d4ded18a0074
-- title:
--   Lemma 3 — the SCD⋆ representation can be taken with $f_1$ continuous
-- statement:
--   Under Assumption 2, there are $f_1, f_2 : T \to \mathbb R$ with $f_1 > 0$ and $f_1$ continuous, and an increasing $\lambda : T \to [0,1]$, such that for every $a \in \Delta(B)$ and $t \in T$,
--   $$\tilde\varphi(a,t) = \lambda(t)\tilde\varphi(a,\overline t) + (1-\lambda(t))\tilde\varphi(a,\underline t), \qquad \tilde\varphi(a,t) = f_1(t)\varphi(a,t) + f_2(t).$$
--   The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - reading: "f1 is continuous in t", f1 being the function of the Kartik et al. (2024, Proposition 1) representation in the proof of Proposition 1 → existence of the full representation (f1 > 0, f2, increasing λ : T → [0, 1]) with f1 continuous on T; reason: the statement refers to an object defined only in the surrounding proof; the representation is made explicit
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Lemma 3, p. 31, PDF p. 33

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

namespace ConstructiveBundling

/-- **Lemma 3** (arXiv:2502.07863v4, Lemma 3, p. 31, in the proof of Proposition 1). Under Assumption 2
(SCD⋆), the representation of Kartik et al. (2024, Proposition 1) used in the proof of Proposition 1
— `f₁, f₂ : T → ℝ` with `f₁ > 0` and an increasing `λ : T → [0, 1]` such that
`ϕ̃(a, t) = λ(t)ϕ̃(a, t̄) + (1 − λ(t))ϕ̃(a, t̲)` for every `a ∈ ∆(B)`, where
`ϕ̃(a, t) = f₁(t)ϕ(a, t) + f₂(t)` — can be taken with `f₁` continuous in `t`. The standing assumptions
of Section 2 are in force. -/
theorem lemma_3 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) :
    ∃ f1 f2 lam : ℝ → ℝ, (∀ t ∈ (typeSpace tlo thi), 0 < f1 t) ∧ ContinuousOn f1 (typeSpace tlo thi) ∧
      MonotoneOn lam (typeSpace tlo thi) ∧ (∀ t ∈ (typeSpace tlo thi), lam t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a ∈ stdSimplex ℝ (Bundle n), ∀ t ∈ (typeSpace tlo thi),
        f1 t * lotteryVirtualValue tlo thi f v a t + f2 t =
          lam t * (f1 thi * lotteryVirtualValue tlo thi f v a thi + f2 thi) +
            (1 - lam t) * (f1 tlo * lotteryVirtualValue tlo thi f v a tlo + f2 tlo) := by sorry

end ConstructiveBundling
