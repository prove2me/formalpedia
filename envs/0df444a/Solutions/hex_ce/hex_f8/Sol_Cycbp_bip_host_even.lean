-- Prove2me | solution 1 for Cycbp.bip_host_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:19:59.876915+00:00
-- url     : https://prove2.me/submissions/5ceb0e11-2ccf-4490-8cae-f829dd7cc476

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_e7.hex_19.Thm_Cycbp_bounded_host_even
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `D_ρ = (k-1)^(ρ-2) · ((k-1)² + 4(k-1) - 3)/2`. -/
def Dbd (k ρ : ℕ) : ℕ := (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `(k-1)^I ≤ 2 · D_I`. -/
theorem pow_le_two_Dbd {k I : ℕ} (hk : 2 ≤ k) (hI : 2 ≤ I) : (k - 1) ^ I ≤ 2 * Dbd k I := by
  unfold Dbd
  obtain ⟨J, rfl⟩ : ∃ J, I = J + 2 := ⟨I - 2, by omega⟩
  have h1 : (k - 1) ^ 2 ≤ 2 * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) := by omega
  calc (k - 1) ^ (J + 2) = (k - 1) ^ J * (k - 1) ^ 2 := pow_add _ _ _
    _ ≤ (k - 1) ^ J * (2 * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) := Nat.mul_le_mul_left _ h1
    _ = 2 * ((k - 1) ^ (J + 2 - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) := by
      rw [show J + 2 - 2 = J by omega]
      ring

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `κ_k ≤ k/2`. -/
theorem kappa_le_half {k : ℕ} (h8 : 8 ≤ k) : max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ k / 2 :=
  max_le (by omega) (by omega)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Theorem B' (bipartite hosts)**, in the form `τ ≤ max(k/2, r(m,k))`. Let `k ≥ 6` be even and
`G` a connected graph on `m ≥ k + 1` vertices with a `k`-path and a proper 2-colouring `c`. Then
every pair with different colours is an edge of `G_I` for every `I ≥ max(k/2, r(m,k))`. -/
theorem solution [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (c : G.Coloring Bool) {I : ℕ}
    (hI : max (k / 2) (rE (Fintype.card V) k) ≤ I) {x y : V} (hxy : c x ≠ c y) :
    (proc k G I).Adj x y := by
  have h1 : k / 2 ≤ I := le_trans (le_max_left _ _) hI
  have h2 : rE (Fintype.card V) k ≤ I := le_trans (le_max_right _ _) hI
  have hb : 1 < k - 1 := by omega
  have h5 : 5 * k ≤ k ^ 2 := by nlinarith
  have hclog : 2 * Fintype.card V + k ^ 2 - 5 * k ≤ (k - 1) ^ I :=
    le_trans (Nat.le_pow_clog hb _) (Nat.pow_le_pow_right (by omega) h2)
  have hD := pow_le_two_Dbd (k := k) (I := I) (by omega) (by omega)
  have hcard' : Fintype.card V ≤ Dbd k I + 1 := by omega
  exact (bounded_host_even hk heven hconn hR (ρ := I) (by omega)
    (fun h8 => le_trans (kappa_le_half h8) h1) hcard hcard').1 c x y hxy
