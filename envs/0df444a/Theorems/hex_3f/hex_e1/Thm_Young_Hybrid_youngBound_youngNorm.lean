-- Prove2me | Theorems.hex_3f.hex_e1.Thm_Young_Hybrid_youngBound_youngNorm
-- name    : Young.Hybrid.youngBound_youngNorm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:05.319085+00:00
-- url     : https://prove2.me/theorems/3fe16aa7-9121-578a-812d-c23358333039
-- title:
--   The optimal constant attains Young's bound
-- statement:
--   If some $D\ge0$ satisfies Young's bound, then so does the optimal constant youngNorm$(\Theta,Q,k,T,N)$ (the infimum is attained).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Norm`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Norm.lean#L33-L48

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem Young.Hybrid.youngBound_youngNorm (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) :
    YoungBound Θ Q k T N (youngNorm Θ Q k T N) := by sorry
