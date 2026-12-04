-- Prove2me | Theorems.hex_45.hex_77.Thm_GlobalTheory_TorusType_exists_char
-- name    : GlobalTheory.TorusType.exists_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:22.827074+00:00
-- url     : https://prove2.me/theorems/457720a1-d1a7-5dda-928f-44d82218ddb2
-- title:
--   Torus Type: exists char
-- statement:
--   The Torus Type construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsPullOfIsSmulPt.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsPullOfIsSmulPt.lean#L20-L29

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusType
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.TorusType.exists_char {S : Type} [CommRing S] {s : Sp S ⟶ Sp R} (g : GtPt D (Over.mk s)) (hb : g.b = 1) (χ : D.X) :
    ∃ u : S, ∀ (S' : Type) [CommRing S'] (f : S →+* S') (z : Sp S') J, Good D.P.L z J →
      (val (g.s χ) (spMap f) z J).val = toStkA z (f u) := by sorry
