-- Prove2me | Theorems.hex_40.hex_67.Thm_ConstGapCircuits_CG_moment_measureProduct
-- name    : ConstGapCircuits.CG.moment_measureProduct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:47.676585+00:00
-- url     : https://prove2.me/theorems/40675b18-1fa7-584d-b3e1-fe70354dd3d7
-- title:
--   Moment operator of an ordered convolution product
-- statement:
--   Let $G$ be a compact Hausdorff group with jointly measurable multiplication, $\nu_1,\dots,\nu_L$ probability measures, and $\rho$ a continuous unitary representation. For the convolution $\nu_1*\cdots*\nu_L$ (formed left to right starting from the point mass at $1$),
--
--   $$M(\nu_1*\cdots*\nu_L,\rho)=M(\nu_1,\rho)\,M(\nu_2,\rho)\cdots M(\nu_L,\rho),$$
--
--   which is (1.16) of the source iterated along a list.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Remark 1.14, eq. (1.16)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.moment_measureProduct {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (l : List (MeasureTheory.Measure G)) (hl : ∀ μ ∈ l, MeasureTheory.IsProbabilityMeasure μ)
    (ρ : UnitaryRep G) :
    moment (measureProduct l) ρ = (l.map (fun μ => moment μ ρ)).prod := by sorry

end ConstGapCircuits
