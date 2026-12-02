-- Prove2me | solution 1 for ProcNetStab.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:55:08.465549+00:00
-- url     : https://prove2.me/submissions/a0e69299-e3e5-401a-ad79-2929343af566

import Mathlib
import Definitions.hex_a0.hex_86.Def_ProcNetStab_Rationalizable
import Definitions.hex_73.hex_bd.Def_ProcNetStab_KWARPS
import Theorems.hex_9b.hex_e6.Thm_ProcNetStab_theorem_1
namespace ProcNetStab

/-- **Lemma 1 (Necessary condition)** (Chiong, Qi, *Stability of Procurement Networks* (authors'
manuscript, 2025), Lemma 1, p.12; proof p.OA-2): if the observed network `g` is rationalizable as
pairwise stable with `k`-anonymous preferences, then `g` satisfies `k`-WARPS.

**Formalization Note** Stated for every `k ∈ ℕ`, every node type `V`, type space `T` and type map
`L`. -/
theorem _root_.solution {V T : Type*} (L : V → T) (g : SimpleGraph V) (k : ℕ)
    (hg : Rationalizable L g k) : KWARPS L g k := by
  first
  | exact (((ProcNetStab.theorem_1 L g k)).mp hg)
  | (intros; exact (((ProcNetStab.theorem_1 L g k)).mp hg))
  | (apply ProcNetStab.theorem_1 <;> first | assumption | infer_instance)

end ProcNetStab
