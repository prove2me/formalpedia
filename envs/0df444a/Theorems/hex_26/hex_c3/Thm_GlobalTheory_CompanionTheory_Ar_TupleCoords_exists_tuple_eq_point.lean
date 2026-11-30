-- Prove2me | Theorems.hex_26.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_TupleCoords_exists_tuple_eq_point
-- name    : GlobalTheory.CompanionTheory.Ar.TupleCoords.exists_tuple_eq_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:19.536751+00:00
-- url     : https://prove2.me/theorems/26c3b2f2-fc3d-5e48-9604-bb2f6184cc99
-- title:
--   Tuple Coords: exists tuple eq point
-- statement:
--   The Tuple Coords construction uses the exists tuple eq point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectivePointCoordsExist.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectivePointCoordsExist.lean#L18-L51

import Mathlib
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_03.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointCoordsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TupleCoords

theorem GlobalTheory.CompanionTheory.Ar.TupleCoords.exists_tuple_eq_point : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (r : ℕ) (p : Sp Ω ⟶ PSpace ℚ r),
    ∃ (x' : Fin (r + 1) → Ω) (hx' : x' ≠ 0), p = point ℚ x' hx' := by sorry
