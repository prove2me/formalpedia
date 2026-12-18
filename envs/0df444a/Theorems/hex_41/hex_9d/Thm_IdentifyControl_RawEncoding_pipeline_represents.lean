-- Prove2me | Theorems.hex_41.hex_9d.Thm_IdentifyControl_RawEncoding_pipeline_represents
-- name    : IdentifyControl.RawEncoding.pipeline_represents
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:55:32.453174+00:00
-- url     : https://prove2.me/theorems/419de46e-ae26-598d-b99d-960a6903871e
-- title:
--   The raw pipeline represents the composite reduction of Appendix C
-- statement:
--   The raw reduction pipeline represents the typed composite reduction of Appendix C.
--
--   Let $\varphi$ be a DNF formula and $\psi$ its preprocessed form (two new $x$- and two new $y$-variables, as in Theorem C.1). Let $D_1$ be the Forbidden Pairs Path Interdiction instance built from $\psi$ in the proof of Theorem C.1. For a list `allE` of all arcs of $D_1$, let $D_4$ be obtained from $D_1$ by
--
--   1. taking three copies (Theorem C.2, with the pairs listed along `allE`),
--   2. subdividing every arc into $2|\mathcal F'|+1$ pieces to make the forbidden pairs disjoint, and
--   3. attaching the switch gadgets (Theorem C.4),
--
--   with source $s'$, sink $t'$ and prescribed arc set $\bar E'$. Then there is such a list `allE` for which the raw instance
--   $$
--   \mathrm{pipeline}(\mathrm{dataQ}(\varphi))
--   $$
--   represents $(D_4, s', t', \emptyset, \bar E')$: its arcs are the images of the arcs of $D_4$ under an injective node numbering and a duplicate-free complete arc enumeration, and its flags mark exactly the arcs of $\bar E'$.
--
--   This connects the typed correctness of the reductions with their raw implementation, which is computable in polynomial time.
--
--   **Formalization Note** "Represents" is `RepAt` of the definition `IdentifyControl_RawEncoding`; the forbidden-pair list of the output is empty, since the instance of Theorem C.4 has no pairs.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22), C.2 (pp. 22-24) and C.4 (pp. 24-27); the constructions are those of the definitions IdentifyControl_PathInterdiction, IdentifyControl_ThreeCopies, IdentifyControl_Subdivide, IdentifyControl_SwitchGadget and IdentifyControl_RawEncoding

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_85.hex_03.Def_IdentifyControl_Subdivide
import Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget
import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding

set_option autoImplicit false

open IdentifyControl IdentifyControl.Subdivide IdentifyControl.SwitchGadget IdentifyControl.ThreeCopies
open IdentifyControl.PathInterdiction BudgetCoreExchange

namespace IdentifyControl.RawEncoding

theorem pipeline_represents (φ : DNF) :
    ∃ allE : List (AE (pre φ)), (∀ e, e ∈ allE) ∧ ∃ (ι : _ → ℕ) (enum : List _),
      RepAt (D4 (Dsub (D2 (Dψ (pre φ)) .s .t) (2 * (L2 (Dψ (pre φ)) allE (L1 (pre φ))).length))
          (.inl (0, .s)) (.inl (2, .t)) (pa1 (L2 (Dψ (pre φ)) allE (L1 (pre φ))))
          (pa2 (L2 (Dψ (pre φ)) allE (L1 (pre φ)))))
        .src .snk [] (inEb (pa1 (L2 (Dψ (pre φ)) allE (L1 (pre φ))))
          (pa2 (L2 (Dψ (pre φ)) allE (L1 (pre φ)))) (EbSub Eb2)) ι enum (pipeline (dataQ φ)) := by sorry

end IdentifyControl.RawEncoding
