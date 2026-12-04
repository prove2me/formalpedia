-- Prove2me | Theorems.hex_1c.hex_93.Thm_GlobalTheory_TorusType_val_tangent
-- name    : GlobalTheory.TorusType.val_tangent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:48:16.343968+00:00
-- url     : https://prove2.me/theorems/1c930e13-9ebc-5d4d-a926-56e2e87c3a14
-- title:
--   Torus Type: val tangent
-- statement:
--   The Torus Type construction uses the val tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsPullOfIsSmulPt.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsPullOfIsSmulPt.lean#L31-L54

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

theorem GlobalTheory.TorusType.val_tangent [IsLocalRing R] {φ : D.X → R} {ν : GtPt D (epsR R)} (ht : GtTanR ν) (hb : ν.b = 1)
    (hφ : ∀ (x : D.X) j, ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D (epsR R) ν.b x) j →
      TrivSqZeroExt.snd (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) =
        TrivSqZeroExt.fst (valR (A := DualNumber R) (𝟙 _) _ ((ν.s x).s j).val) * φ x)
    (χ : D.X) {S' : Type} [CommRing S'] (f : DualNumber R →+* S') (z : Sp S') {J} (hJ : Good D.P.L z J) :
    (val (ν.s χ) (spMap f) z J).val = toStkA z (f (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (φ χ))) := by sorry
