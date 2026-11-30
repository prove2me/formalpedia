-- Prove2me | Theorems.hex_03.hex_1c.Thm_ThreeSum_BandRawA_finiteAEquiv_value
-- name    : ThreeSum.BandRawA.finiteAEquiv_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:07:16.195902+00:00
-- url     : https://prove2.me/theorems/031c0b43-e505-4138-a225-cc4ecce22c4f
-- title:
--   Band Raw A: finite AEquiv value
-- statement:
--   The Band Raw A construction uses the finite AEquiv value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BandRawAFiniteSlices.lean#L86-L90
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BandRawAFiniteSlices.lean#L86-L90

import Definitions.hex_8c.hex_dd.Def_Submission_ThreeSum_BandRawAFinite
import Definitions.hex_fc.hex_e7.Def_Submission_ThreeSum_BandRawAFiniteSlices
set_option autoImplicit false
open ThreeSum ThreeSum.BandRawA
open BandCandidateRows Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

theorem ThreeSum.BandRawA.finiteAEquiv_value (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length)
    (A : ℕ → ℤ) (j : Fin (row n g s (rs.getD s default)).length) :
    valueAt n g rs A (finiteAEquiv n g rs s hs j).val.val=
      A (BandPartition.start g (rs.getD s default).a+j.val) := by sorry
