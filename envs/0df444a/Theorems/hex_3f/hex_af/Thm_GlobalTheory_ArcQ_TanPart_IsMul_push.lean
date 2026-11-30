-- Prove2me | Theorems.hex_3f.hex_af.Thm_GlobalTheory_ArcQ_TanPart_IsMul_push
-- name    : GlobalTheory.ArcQ.TanPart.IsMul.push
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:23:56.324552+00:00
-- url     : https://prove2.me/theorems/3fafea03-777c-5ea4-babb-417fefe62db1
-- title:
--   Is Mul: push
-- statement:
--   The Is Mul construction uses the push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcPointTangentPart.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcPointTangentPart.lean#L32-L35

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.Frames.ChgBC
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TanPart
variable {B B' Z Z' : Scheme.{0}} {G : Over B} [GrpObj G] {G' : Over B'} [GrpObj G'] {f : B' ⟶ B}
  {φ : G'.left ⟶ G.left}

theorem GlobalTheory.ArcQ.TanPart.IsMul.push (hφ : IsGrpPullback G' G f φ) {a b c : Z ⟶ G'.left} (h : IsMul G' a b c) :
    IsMul G (a ≫ φ) (b ≫ φ) (c ≫ φ) := by sorry
