-- Prove2me | Theorems.hex_03.hex_74.Thm_WeakCosmicCensorship_riemann_bianchi
-- name    : WeakCosmicCensorship.riemann_bianchi
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T23:51:59.92074+00:00
-- url     : https://prove2.me/theorems/03741e80-df9b-58ce-a4c7-8a576945bb32
-- title:
--   The algebraic Bianchi identity for the Riemann tensor
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U$ and $R^a{}_{bcd}$ its Riemann tensor in the chart convention
--   $$R^a{}_{bcd} = \partial_c\Gamma^a{}_{db} - \partial_d\Gamma^a{}_{cb} + \Gamma^a{}_{ce}\Gamma^e{}_{db} - \Gamma^a{}_{de}\Gamma^e{}_{cb}.$$
--
--   **Conclusion:** at every point of $U$,
--   $$R^a{}_{bcd} + R^a{}_{cdb} + R^a{}_{dbc} = 0 .$$
--   This is the first (algebraic) Bianchi identity: the cyclic sum of the last three indices vanishes. It is purely algebraic — no derivative of the curvature is involved — and it holds for the Riemann tensor of any torsion-free connection compatible with the metric.
--
--   It is the first of the three symmetries of the curvature tensor; together with antisymmetry in each pair it forces the pair-exchange symmetry $R_{abcd} = R_{cdab}$, which is what contracts the curvature to the scalar curvature.
-- source:
--   Wald, General Relativity (1984), sec. 3.2; the identity is algebraic in the Christoffel symbols

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem riemann_bianchi (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (a b c d : Fin 4) (x : Coords) (hx : x ∈ U) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by sorry
end WeakCosmicCensorship
