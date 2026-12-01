-- Prove2me | Theorems.hex_41.hex_96.Thm_StudentTeacher976_Adaptivity_causal_parallel_batch_sequentialization
-- name    : StudentTeacher976.Adaptivity.causal_parallel_batch_sequentialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:11.973988+00:00
-- url     : https://prove2.me/theorems/41963547-f214-578d-9d50-1bd84be4e3f2
-- title:
--   Causal sequentialization of parallel batches in the product round budget
-- statement:
--   Fix a level-$i$ refutable presentation $P$ of $R$, polynomial-time length functions $r,q$, and a uniform winning student $f$ with the prescribed shape. Suppose the effective query count $q(\max\{1,n\})$ is positive at every input length. There is a uniform student $g$ for the same presentation such that
--
--   $$f\text{ wins }[r,q]\quad\Longrightarrow\quad g\text{ wins }[rq,1].$$
--
--   More precisely, $g$ satisfies UniformStudent, StudentShape and StudentWins with round function $m\mapsto r(m)q(m)$ and one query per round. The same raw input length determines both factors, and the original refutation width is unchanged, including at the empty input.
--
--   This is causal sequentialization of simultaneous batches. It trades each original batch for a block of single-query rounds. It does not allow replies in an unfinished block to affect the computation of its remaining candidates, nor does it give a simulation using only $r$ or $r+1$ rounds. No computational teacher or presentation translator is assumed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 (causal student input, simultaneous batches and universal reply histories), §1.2.1 pp.6–8 distinction between rounds and parallel queries. Derived operational sequential simulation with product round budget, the same fixed presentation and unchanged raw-length resources.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.causal_parallel_batch_sequentialization (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hqpos : ∀ n,0<resource q n) (f : Student)
    (hf : UniformStudent i f) (hs : StudentShape P r q f) (hw : StudentWins P r q f) :
    ∃ g : Student,UniformStudent i g ∧
      StudentShape P (fun m => r m*q m) (fun _ => 1) g ∧
      StudentWins P (fun m => r m*q m) (fun _ => 1) g := by sorry
