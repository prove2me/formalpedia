-- Prove2me | solution 1 for WeakCosmicCensorship.riemannLower_antisymm_last
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T00:38:22.933903+00:00
-- url     : https://prove2.me/submissions/42417321-3c9e-46de-ac56-4c10215d2c95

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

lemma riemann_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring

theorem solution  (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  simp only [riemannLower]
  calc ∑ e : Fin 4, g x a e * riemann g e b c d x
      = ∑ e : Fin 4, -(g x a e * riemann g e b d c x) :=
        Finset.sum_congr rfl fun e _ => by rw [riemann_antisymm_last, mul_neg]
    _ = - ∑ e : Fin 4, g x a e * riemann g e b d c x := by
        simp [Finset.sum_neg_distrib]

/-! ## B. The quadratic part of the double contraction

Contracting the quadratic term of the Gauss equation with the induced inverse metric gives
`(tr k)^2 - k·k`, which is the extrinsic part of `2G_nn`.  The identity is pure algebra in `k`,
using only that `k` and the induced inverse metric are symmetric; with three dimensions it can be
checked by expanding the sums into their nine-terms and closing by `ring`. -/
