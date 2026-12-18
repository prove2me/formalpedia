-- Prove2me | Theorems.hex_02.hex_94.Thm_EFXMultigraph_lemma_2_8
-- name    : EFXMultigraph.lemma_2_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:54.462131+00:00
-- url     : https://prove2.me/theorems/02948c88-e5a1-528b-ae55-831675b45758
-- title:
--   Lemma 2.8 — in a unitary orientation envy implies resentment
-- statement:
--   Lemma 2.8 (arXiv:2606.18665v1, p. 9). In a unitary orientation $X$, if an agent $j$ envies an agent $i$, then $j$ also resents $i$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Lemma 2.8, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 2.8 (arXiv:2606.18665v1, p. 9). In a unitary orientation `X`, if an agent `j` envies an
agent `i`, then `j` also resents `i`. -/
theorem lemma_2_8 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X) (i j : Fin n) (hji : j ≠ i)
    (henvy : Envies I.v X j i) :
    Resents U X j i := by sorry

end EFXMultigraph
