-- Prove2me | Theorems.hex_17.hex_40.Thm_AdlerVonStengel2026_bijection_feasible
-- name    : AdlerVonStengel2026.bijection_feasible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:39:51.124127+00:00
-- url     : https://prove2.me/theorems/17405bdd-16cc-5e38-939c-ae01db764975
-- title:
--   Section 6 (i): bijections when the Dantzig system is feasible
-- statement:
--   Let $M>0$, let $(\bar z,w^*)$ be an optimum of $P_M$ with $\mathbf1^\top\bar z<M$, let the assumption on $M$ for $G_M$ hold, and let the Dantzig system be feasible. Then $(h,\sigma)\mapsto(Mh,1)/(1+M\mathbf1^\top h)$ maps column equilibria of $E_M$ to column equilibria of $F_M$, $(p,t)\mapsto(p/(Mt),1-\mathbf1^\top p/(Mt))$ maps column equilibria of $F_M$ to column equilibria of $E_M$, the two maps are inverse to each other on these sets, and $F_M$ and $G_M$ have exactly the same column equilibrium strategies.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 6 (i)

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem bijection_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (hB : GoodBound A b c M) (hf : ∃ z, DantzigSol A b c z) :
    (∀ h, IsColEq (Emat A b c M) h →
      IsColEq (Fmat A b c M) (mapEF M h) ∧ mapFE M (mapEF M h) = h) ∧
    (∀ a, IsColEq (Fmat A b c M) a →
      IsColEq (Emat A b c M) (mapFE M a) ∧ mapEF M (mapFE M a) = a) ∧
    (∀ a, IsColEq (Fmat A b c M) a ↔ IsColEq (Gmat A b c M) a) := by sorry

end AdlerVonStengel2026
