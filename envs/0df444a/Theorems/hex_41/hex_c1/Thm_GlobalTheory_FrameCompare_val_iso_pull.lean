-- Prove2me | Theorems.hex_41.hex_c1.Thm_GlobalTheory_FrameCompare_val_iso_pull
-- name    : GlobalTheory.FrameCompare.val_iso_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:34:08.545647+00:00
-- url     : https://prove2.me/theorems/41c15003-3d44-5363-a3ca-7b04523227ee
-- title:
--   Frame Compare: val iso pull
-- statement:
--   The Frame Compare construction uses the val iso pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsEntireUnitAppellHumbertFrameRatio.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsEntireUnitAppellHumbertFrameRatio.lean#L24-L40

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_31.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatio
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open GlobalTheory.PullHermitian
variable {X Y : Scheme.{0}} (x : Sp ℂ ⟶ X) {L : LB Y} {L' : LB X} (φ : X ⟶ Y)

theorem GlobalTheory.FrameCompare.val_iso_pull (w : LB.Iso L' (L.pull φ)) (hw : w.IsGen) (j j' : L.ι) (i i' : L'.ι)
    (hj : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ L.U j) (hj' : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ L.U j')
    (hi : ⊤ ≤ x ⁻¹ᵁ L'.U i) (hi' : ⊤ ≤ x ⁻¹ᵁ L'.U i') :
    valAt' x _ (w.s (ix φ j i)).val * valAt' x (L'.U i ⊓ L'.U i') (L'.g i i').val =
      valAt' (x ≫ φ) (L.U j ⊓ L.U j') (L.g j j').val * valAt' x _ (w.s (ix φ j' i')).val := by sorry
