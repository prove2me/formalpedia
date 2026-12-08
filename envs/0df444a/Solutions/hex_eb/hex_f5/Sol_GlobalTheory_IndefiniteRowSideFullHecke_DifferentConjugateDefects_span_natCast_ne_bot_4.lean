-- Prove2me | solution 4 for GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.span_natCast_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:55.569886+00:00
-- url     : https://prove2.me/submissions/8eb6fd33-1940-4382-bfe2-ec6dbbf1904d

import Mathlib
import Definitions.hex_3e.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SchurLatticeConjugates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
theorem solution {K : Type} [Field K] [NumberField K] (n' : ℕ+) :
    Ideal.span {((n' : ℕ) : 𝓞 K)} ≠ ⊥ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
