-- Prove2me | Theorems.hex_1b.hex_c2.Thm_StudentTeacher976_Adaptivity_normalization_preserves_supplied_advice
-- name    : StudentTeacher976.Adaptivity.normalization_preserves_supplied_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:06:02.941832+00:00
-- url     : https://prove2.me/theorems/1bc25517-bfd5-565f-9219-a2d271cdb0a7
-- title:
--   Witness normalization preserves the exact supplied advice family
-- statement:
--   Fix a hierarchy level $i$, an exact-length witness presentation $W$ for $L$, a tuple student $f$, and a supplied family of advice words $a(n)$. Suppose one uniform oracle function realizes $f$ when given its structured input $s$ together with $a(|s|)$. There is one uniform oracle function realizing the source normalization $N_Wf$ using exactly the same advice word:
--
--   $$F(\langle s,a(|s|)\rangle)=\langle f(X,t,H)\rangle\quad\Longrightarrow\quad G(\langle s,a(|s|)\rangle)=\langle N_Wf(X,t,H)\rangle.$$
--
--   Here $s$ encodes the tuple $X$, unary round $t+1$, and preceding reply batches $H$. Both uniform functions belong to $\mathrm{FP}^{\Sigma_i^p}$. The advice family need not be computable. The transformation itself requires no advice bound; if the original family has a polynomial length bound, exactly that family and bound remain valid after normalization. Correctness holds on every structured input. This extends the paper's uniform normalization computation to an explicitly supplied advice interface.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 first paragraph on normalization, and pp20–21 advice-based simulation. Operational extension: the uniform normalization processor postprocesses supplied guesses while retaining the exact original advice interface.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_preserves_supplied_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (f : TupleStudent) (a : ℕ → Word)
    (hf : ∃ F : Word → Word, InFP i F ∧ ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
      let s := tup [tup X,List.replicate (t+1) true,tup (H.map fun B => tup (B.map encodeReply))]
      F (tup [s,a s.length])=tup ((f X t H).map tup)) :
    ∃ G : Word → Word, InFP i G ∧ ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
      let s := tup [tup X,List.replicate (t+1) true,tup (H.map fun B => tup (B.map encodeReply))]
      G (tup [s,a s.length])=tup ((normalize W f X t H).map tup) := by sorry
