-- Prove2me | Theorems.hex_08.hex_ca.Thm_StudentTeacher976_Adaptivity_uniform_witness_batch_normalization_processor
-- name    : StudentTeacher976.Adaptivity.uniform_witness_batch_normalization_processor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:02:39.258432+00:00
-- url     : https://prove2.me/theorems/08caf438-d160-5e68-b2e3-dc29240e7fcd
-- title:
--   One uniform normalization processor for explicit witness batches
-- statement:
--   Fix a hierarchy level $i$, a language $L$, and an exact-length witness presentation $W$ whose verifier is in $\Delta_{i+1}^p$. There is one uniform processor $N\in\mathrm{FP}^{\Sigma_i^p}$ for explicit input tuples $X$, simultaneous candidate batches $V$, and preceding reply batches $H$ such that
--
--   $$N(\langle\langle X\rangle,\langle V\rangle,\langle H\rangle\rangle)=\langle N_W(V;X,H)\rangle.$$
--
--   Here $N_W$ replaces each candidate coordinate by the first exact-length valid witness in the corresponding prior reply coordinates followed by current candidate coordinates, retaining that original coordinate if none is valid. The processor is chosen before $X,V,H$ and does not depend on a student producing $V$. It preserves the batch and row shapes by construction and handles empty batches and malformed shapes. This isolates the uniform computation in the source's normalization step so different student realizers can reuse it.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 first and second paragraphs, preservation and combination of verified witnesses during student normalization. Student-independent processing of the exact published normalization operation.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_witness_batch_normalization_processor (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ N : Word → Word, InFP i N ∧ ∀ (X : List Word) (V : List (List Word))
      (H : List (List TupleReply)),
      N (tup [tup X,tup (V.map tup),tup (H.map fun B => tup (B.map encodeReply))]) =
        tup ((normalize W (fun _ _ _ => V) X 0 H).map tup) := by sorry
