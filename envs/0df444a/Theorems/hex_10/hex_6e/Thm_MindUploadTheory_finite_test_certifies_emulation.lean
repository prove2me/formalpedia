-- Prove2me | Theorems.hex_10.hex_6e.Thm_MindUploadTheory_finite_test_certifies_emulation
-- name    : MindUploadTheory.finite_test_certifies_emulation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:52.147922+00:00
-- url     : https://prove2.me/theorems/106efcd0-df68-5c03-8c07-ba1ffbeb2909
-- title:
--   Finite tests certify an emulation of a finite-state system
-- statement:
--   Let $A$ and $B$ be deterministic Moore machines over the same input alphabet $I$ and output set $O$. Machine $A$ has states $\{0,\dots,n-1\}$, transition map $\delta_1$ and output map $\lambda_1$; machine $B$ has states $\{0,\dots,m-1\}$, transition map $\delta_2$ and output map $\lambda_2$. For a word $w \in I^*$ write $\delta^*(s,w)$ for the state reached from $s$ after reading $w$ letter by letter. Fix start states $p$ of $A$ and $q$ of $B$. If
--
--   $$\lambda_1(\delta_1^*(p,w)) = \lambda_2(\delta_2^*(q,w)) \quad \text{for every word } w \text{ with } |w| \le n+m-2,$$
--
--   then the same equality holds for every word $w \in I^*$.
--
--   In the formal program of mind-upload.com, $A$ models the original system and $B$ a candidate emulation with known bounds on the number of states. The theorem says that a finite battery of input experiments certifies that the emulation reproduces every behaviour of the original.
--
--   **Formalization Note** States are `Fin n` and `Fin m`, words are `List I` read with `List.foldl`, and $n+m-2$ is natural-number subtraction.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T1, https://mind-upload.com/projects/theory/#formal-t1 . Background: E. F. Moore, Gedanken-Experiments on Sequential Machines, in Automata Studies (1956), https://doi.org/10.1515/9781400882618-006 .

import Mathlib.Data.Fin.Basic

namespace MindUploadTheory
theorem finite_test_certifies_emulation {I O : Type*} (n m : Nat)
    (step₁ : Fin n → I → Fin n) (out₁ : Fin n → O)
    (step₂ : Fin m → I → Fin m) (out₂ : Fin m → O) (p : Fin n) (q : Fin m)
    (h : ∀ w : List I, w.length ≤ n + m - 2 →
      out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q)) :
    ∀ w : List I, out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q) := by sorry
end MindUploadTheory
