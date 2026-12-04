-- Prove2me | Theorems.hex_35.hex_a5.Thm_AdlerVonStengel2026_von_stengel
-- name    : AdlerVonStengel2026.von_stengel
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:39:26.43567+00:00
-- url     : https://prove2.me/theorems/35a5f673-d45c-5b43-8519-161d7ba5a848
-- title:
--   Theorem 3: von Stengel's game
-- statement:
--   Let $M>0$, let $(\bar z,w^*)$ be an optimum of $P_M$ with $\mathbf1^\top\bar z<M$, and let $v$ be the value of $F_M$. Then (i) $v\ge0$. (ii) $v=0$ iff the Dantzig system is feasible; at $v=0$ every column equilibrium $(p,t)$ has $t>0$, $(p/t,0)$ is an optimum of $P_M$, $(p,t)$ is recovered from $z=p/t$ as $(z,1)/(1+\mathbf1^\top z)$, and $p/t$ gives optimal solutions of $(D)$ and $(P)$; conversely every optimum $(z,0)$ of $P_M$ gives the column equilibrium $(z,1)/(1+\mathbf1^\top z)$, from which $z$ is recovered. (iii) $v>0$ iff the Dantzig system is infeasible; at $v>0$, $v=w^*/(M+1+w^*)$, every row equilibrium $(q,r,s)$ has $r=0$, $s=v$, $q$ is a Farkas certificate, $(q/(1-v),0,0)$ is an optimum of $D_M$ and maps back to $(q,r,s)$; and every optimum $(u,\lambda,\rho)$ of $D_M$ has $\lambda=\rho=0$, gives the row equilibrium $((1-v)u,0,v)$, and is recovered from it.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 4, Theorem 3

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem von_stengel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (v : ℝ) (hv : IsValue (Fmat A b c M) v) :
    0 ≤ v ∧
    (v = 0 ↔ ∃ z, DantzigSol A b c z) ∧
    (v = 0 →
      (∀ a, ColGuarantees (Fmat A b c M) a v →
        0 < a none ∧ IsPMOpt A b c M (fun i => a (some i) / a none) 0 ∧
        (fun o => Option.elim o (1 / (1 + ∑ i, a (some i) / a none))
          (fun i => a (some i) / a none / (1 + ∑ i, a (some i) / a none))) = a ∧
        IsOptD A b c (fun k => a (some (Sum.inl k)) / a none) ∧
        IsOptP A b c (fun j => a (some (Sum.inr j)) / a none)) ∧
      (∀ z, IsPMOpt A b c M z 0 →
        ColGuarantees (Fmat A b c M)
          (fun o => Option.elim o (1 / (1 + ∑ i, z i)) (fun i => z i / (1 + ∑ i, z i))) v ∧
        (fun i => z i / (1 + ∑ i, z i) / (1 / (1 + ∑ i, z i))) = z)) ∧
    (0 < v ↔ ¬ ∃ z, DantzigSol A b c z) ∧
    (0 < v →
      v = ws / (M + 1 + ws) ∧
      (∀ q, RowGuarantees (Fmat A b c M) q v →
        q (some none) = 0 ∧ q none = v ∧ IsFarkas A b c (fun i => q (some (some i))) ∧
        IsDMOpt A b c M (fun i => q (some (some i)) / (1 - v)) 0 0 ∧
        (fun o => Option.elim o v
          (fun o' => Option.elim o' 0 (fun i => (1 - v) * (q (some (some i)) / (1 - v))))) = q) ∧
      (∀ u lam rho, IsDMOpt A b c M u lam rho → lam = 0 ∧ rho = 0 ∧
        RowGuarantees (Fmat A b c M)
          (fun o => Option.elim o v (fun o' => Option.elim o' 0 (fun i => (1 - v) * u i))) v ∧
        (fun i => (1 - v) * u i / (1 - v)) = u)) := by sorry

end AdlerVonStengel2026
