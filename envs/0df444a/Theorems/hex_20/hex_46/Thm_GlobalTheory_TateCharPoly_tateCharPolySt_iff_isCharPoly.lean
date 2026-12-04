-- Prove2me | Theorems.hex_20.hex_46.Thm_GlobalTheory_TateCharPoly_tateCharPolySt_iff_isCharPoly
-- name    : GlobalTheory.TateCharPoly.tateCharPolySt_iff_isCharPoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:10.854654+00:00
-- url     : https://prove2.me/theorems/20463dc5-99a1-5445-b678-9a3a80f2fcad
-- title:
--   Tate Char Poly: tate Char Poly St iff is Char Poly
-- statement:
--   The Tate Char Poly construction uses the tate Char Poly St iff is Char Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L32-L39

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TateCharPoly
open ThetaDetCompare ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)}

theorem GlobalTheory.TateCharPoly.tateCharPolySt_iff_isCharPoly : Published.TateCharPolySt ↔
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Sp K)) (ψ : P.A ⟶ P.A), IsMonHom ψ →
      ∃ χ : Polynomial ℤ, χ.Monic ∧ χ.natDegree = 2 * P.g ∧ IsCharPoly P ψ χ := by sorry
