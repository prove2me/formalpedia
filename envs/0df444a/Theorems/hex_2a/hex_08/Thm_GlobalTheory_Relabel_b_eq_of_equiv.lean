-- Prove2me | Theorems.hex_2a.hex_08.Thm_GlobalTheory_Relabel_b_eq_of_equiv
-- name    : GlobalTheory.Relabel.b_eq_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:35:14.864659+00:00
-- url     : https://prove2.me/theorems/2a081941-21d1-5dde-b3c9-065675782293
-- title:
--   Relabel: b eq of equiv
-- statement:
--   The Relabel construction uses the b eq of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcTorsionLabelsActionCompat.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcTorsionLabelsActionCompat.lean#L15-L24

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionLabelsActionCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel
open GlobalTheory.TorusExt

theorem GlobalTheory.Relabel.b_eq_of_equiv {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F]
    [Algebra (FractionRing R) F] (hB : D.TauBimult) {j : ℕ} (hj : 0 < j) {p p' : QkPt D F j}
    (h : QkPt.Equiv D F p p') (hy : p.y = 0) (hy' : p'.y = 0) : p'.g.b = p.g.b := by sorry
