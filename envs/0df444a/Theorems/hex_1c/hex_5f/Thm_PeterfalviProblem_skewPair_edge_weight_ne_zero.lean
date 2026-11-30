-- Prove2me | Theorems.hex_1c.hex_5f.Thm_PeterfalviProblem_skewPair_edge_weight_ne_zero
-- name    : PeterfalviProblem.skewPair_edge_weight_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:36:05.01321+00:00
-- url     : https://prove2.me/theorems/1c5f5e92-deb2-45b1-b981-c8255ec75e92
-- title:
--   Peterfalvi Problem: skew Pair edge weight ne zero
-- statement:
--   `K(p) = p₁^{e²} - p₀^{e²} ≠ 0`, because `z ↦ z^{e²}` is injective and `p₀ ≠ p₁`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L223-L234
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L223-L234

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.skewPair_edge_weight_ne_zero {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {p₀ p₁ : normOneUnits p q} (hpp : normOneVal p₀ = normOneVal p₁ + 1) :
    normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e) ≠ 0 := by sorry
