-- Prove2me | Theorems.hex_36.hex_37.Thm_GlobalTheory_TorusTangent_gm_linCombIso
-- name    : GlobalTheory.TorusTangent.gm_linCombIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:17:57.815542+00:00
-- url     : https://prove2.me/theorems/36379b52-4fdf-57f6-aef0-8838156587c4
-- title:
--   Torus Tangent: gm lin Comb Iso
-- statement:
--   The Torus Tangent construction uses the gm lin Comb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L88-L94

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}}

theorem GlobalTheory.TorusTangent.gm_linCombIso {Y Z : Scheme.{0}} {L M : LB X} {K : Type} [Fintype K] (w : LB.Iso L M) (φ : K → (Y ⟶ X))
    (ε : K → ℤ) (r : Z ⟶ Y) (z : Z) (p : K → M.ι) (q : K → L.ι) (h : r z ∈ LB.wchart M φ p ⊓ LB.wchart L φ q) :
    gm r z (LB.wchart M φ p ⊓ LB.wchart L φ q) ((LB.linCombIso w φ ε).s (p, q)) =
      ∏ k, gm (r ≫ φ k) z (M.U (p k) ⊓ L.U (q k)) (w.s (p k, q k)) ^ ε k := by sorry
