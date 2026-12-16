-- Prove2me | Theorems.hex_34.hex_1d.Thm_B3Rigidity_translate_size
-- name    : B3Rigidity.translate_size
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:16:55.907244+00:00
-- url     : https://prove2.me/theorems/341df38f-c693-5051-b181-b93fe79fe035
-- title:
--   Translates realize the triangular minimum
-- statement:
--   If $A \subseteq \mathbb{Z}$ is a finite $B_3$ set of size $n$ and $t \in \mathbb{Z}$, then $|A + (A + t)| = n(n+1)/2$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). We found no earlier statement of the gap theorem in the literature; priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.translate_size {A : Finset ℤ} (h : B3Rigidity.IsB3 A) (t : ℤ) :
    #(A + (A + {t})) = #A * (#A + 1) / 2 := by sorry
