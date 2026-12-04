-- Prove2me | Theorems.hex_32.hex_07.Thm_NodeStableProj_Main_prog_graph_stage
-- name    : NodeStableProj.Main.prog_graph_stage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:42.537157+00:00
-- url     : https://prove2.me/theorems/320744ca-ddf6-5d06-9921-0ae4719609fa
-- title:
--   Release program: from N, the padded relabelled graph is written in 39n + 40m + 8N + 40 steps
-- statement:
--   Let `P` contain the preamble blocks, `vs` be duplicate-free, all endpoints of `es` lie in `vs`, `n = |vs| ≤ N`, `m = |es|`, and the pointers satisfy `PgA D n m N`. Starting at position 57 with the input integer memory and tape cursor 1, within `39n + 40m + 8N + 40` steps the machine reaches position 140 with cursor `1+n`, real memory unchanged, real registers other than 7 and 9 unchanged, `PgA D n m N` preserved, and an integer memory `I'` such that on all addresses `z < 4+N+2m`: negative cells are 0; cell 0 holds `D`; for `x < N`, cell `4+x` is non-negative and equals `vs_j` whenever `x = qv t N j`; and cell `4+N+j` holds the new label `psiT t vs N` of the `j`-th endpoint of `es`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_graph_stage {P : Program} {t : ℕ → unitInterval} {M : ℤ → ℝ}
    (hP : Parts P) (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hnd : vs.Nodup)
    (hes : ∀ x ∈ natflat es, x ∈ vs) (n m N : ℕ) (hn : vs.length = n) (hm : es.length = m)
    (hnN : n ≤ N) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (g : PgA D n m N Pt) :
    To P t (39 * n + 40 * m + 8 * N + 40) (mk 57 R Pt M (I0f (inL D vs es)) 1)
      (fun st => ∃ R' Pt' I', st = mk 140 R' Pt' M I' (1 + n) ∧
        (∀ r, r ≠ 7 → r ≠ 9 → R' r = R r) ∧ PgA D n m N Pt' ∧
        (∀ z : ℤ, z < 4 + N + 2 * m → (z < 0 → I' z = 0) ∧ (z = 0 → I' z = D) ∧
          (∀ x < N, z = 4 + x → 0 ≤ I' z ∧ (∀ j (h : j < vs.length), x = qv t N j →
            I' z = vs[j])) ∧
          (∀ j (h : j < (natflat es).length), z = 4 + N + j →
            I' z = psiT t vs N ((natflat es)[j])))) := by sorry

end NodeStableProj.Main
