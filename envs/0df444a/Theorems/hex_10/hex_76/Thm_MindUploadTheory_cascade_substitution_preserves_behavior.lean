-- Prove2me | Theorems.hex_10.hex_76.Thm_MindUploadTheory_cascade_substitution_preserves_behavior
-- name    : MindUploadTheory.cascade_substitution_preserves_behavior
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:38:30.366737+00:00
-- url     : https://prove2.me/theorems/1076d0b7-b5e8-51aa-9515-4e51e95735e1
-- title:
--   Replacing the upstream module of a cascade by an equivalent one preserves behaviour
-- statement:
--   Consider a cascade of two deterministic modules. The upstream module $A$ has states $S_A$, transition $\delta_A : S_A \times I \to S_A$ and output $\lambda_A : S_A \to M$; the downstream module $B$ has states $S_B$, transition $\delta_B : S_B \times M \to S_B$ and output $\lambda_B : S_B \to O$. At each step the composite reads an input $i$, moves $A$ by $i$ and moves $B$ by the current output of $A$; its output is that of $B$. Let $A'$ be another upstream module and $a, a'$ states with
--
--   $$\lambda_A(\delta_A^*(a,w)) = \lambda_{A'}(\delta_{A'}^*(a',w)) \quad \text{for every word } w.$$
--
--   Then for every state $s$ of $B$ and every word $w$, the composites started from $(a, s)$ and $(a', s)$ give the same output after $w$.
--
--   In the replacement pillar of the mind-upload.com program this is the basic step of replacing parts one at a time: substituting an equivalent module never changes the behaviour of the whole system.
--
--   **Formalization Note** The composite step is `fun (p : SA × SB) i => (stepA p.1 i, stepB p.2 (outA p.1))`, read with `List.foldl`.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading' (second edition), item T17, https://mind-upload.com/projects/theory/#formal-t17 .

import Mathlib.Logic.Basic

namespace MindUploadTheory
theorem cascade_substitution_preserves_behavior {I M O SA SA' SB : Type*}
    (stepA : SA → I → SA) (outA : SA → M) (stepA' : SA' → I → SA') (outA' : SA' → M)
    (stepB : SB → M → SB) (outB : SB → O) (a : SA) (a' : SA')
    (hA : ∀ w : List I, outA (w.foldl stepA a) = outA' (w.foldl stepA' a')) (s : SB) :
    ∀ w : List I,
      outB (w.foldl (fun (p : SA × SB) (i : I) => (stepA p.1 i, stepB p.2 (outA p.1))) (a, s)).2 =
      outB (w.foldl (fun (p : SA' × SB) (i : I) => (stepA' p.1 i, stepB p.2 (outA' p.1))) (a', s)).2 := by sorry
end MindUploadTheory
