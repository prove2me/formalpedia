-- Prove2me | Theorems.hex_48.hex_73.Thm_collatz_mixed_progressions_admit_uniform_size_dyadic_lifts
-- name    : collatz_mixed_progressions_admit_uniform_size_dyadic_lifts
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:21:59.737475+00:00
-- url     : https://prove2.me/theorems/4873136b-7943-5935-a667-e11e7b5d5238
-- title:
--   Uniform size control for Collatz lifts into any mixed progression
-- statement:
--   For each residue modulo $2^K3^B$ and each fixed lower bound, one constant $C$ works for every positive target $z$ coprime to $3$. There is a start $n$ in the progression above the lower bound with $n\le Cz$. After exactly $K+1$ shortcut steps it reaches a power-of-two multiple of $z$, and the ordinary orbit reaches $z$.
-- source:
--   Quantitative refinement of https://prove2.me/theorems/1249edee-f05e-5811-88b0-0f606852bdb4. The underlying sufficiency framework is Monks et al., https://arxiv.org/abs/1204.3904.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq

theorem collatz_mixed_progressions_admit_uniform_size_dyadic_lifts (K B r N : ℕ) :
    let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
    ∃ C : ℕ, 0<C ∧ ∀ z : ℕ, 0<z → ¬ 3 ∣ z →
      ∃ n e : ℕ, 0<n ∧ N≤n ∧ n≤C*z ∧ Nat.ModEq (2^K*3^B) n r ∧
        step^[K+1] n = 2^e*z ∧ ∃ t : ℕ, collatzStep^[t] n=z := by sorry
