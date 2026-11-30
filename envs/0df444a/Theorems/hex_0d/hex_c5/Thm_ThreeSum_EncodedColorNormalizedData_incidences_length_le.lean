-- Prove2me | Theorems.hex_0d.hex_c5.Thm_ThreeSum_EncodedColorNormalizedData_incidences_length_le
-- name    : ThreeSum.EncodedColorNormalizedData.incidences_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:39:13.809382+00:00
-- url     : https://prove2.me/theorems/0dc53593-0f29-4ccb-a669-b3494ae0f2dc
-- title:
--   Encoded Color Normalized Data: incidences length le
-- statement:
--   The Encoded Color Normalized Data construction uses the incidences length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorNormalizedData.lean#L38-L44
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorNormalizedData.lean#L38-L44

import Definitions.hex_79.hex_b6.Def_Submission_ThreeSum_EncodedColorLayout
import Definitions.hex_0f.hex_c0.Def_Submission_ThreeSum_EncodedColorParameterData
import Definitions.hex_b2.hex_97.Def_Submission_ThreeSum_EncodedColorPrimeCosts
import Definitions.hex_d0.hex_7e.Def_Submission_ThreeSum_EncodedColorNormalizedData
set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorNormalizedData
open Light Scales BandScales ColorClassLists BandRawA EncodedColorLayout

theorem ThreeSum.EncodedColorNormalizedData.incidences_length_le {A B C : List ℤ} {n : ℕ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (ha : A.length ≤ n) (hb : B.length ≤ n) (hc : C.length ≤ n) :
    (incidences n A B C hsA hsB hsC).length ≤ bandSize n*ColorBandBounds.count n (bandSize n) := by sorry
