-- Prove2me | Theorems.hex_36.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_equiv
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.gx_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:05:07.86598+00:00
-- url     : https://prove2.me/theorems/36d83f0f-071c-4139-8378-74f370bacaa0
-- title:
--   Tor: gx equiv
-- statement:
--   The Tor construction uses the gx equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean#L224-L227

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.gx_equiv {n : ℕ} {p p' : QkPt D F n} (h : QkPt.Equiv D F p p') :
    ∃ z, p'.y = p.y + n • z ∧ ∀ χ, gx σ hJ p'.g χ = gx σ hJ p.g χ * ix σ hJ z χ := by sorry
