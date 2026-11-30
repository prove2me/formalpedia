-- Prove2me | Theorems.hex_0d.hex_dc.Thm_Csg_idsUnifQ_mem
-- name    : Csg.idsUnifQ_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:12:31.007214+00:00
-- url     : https://prove2.me/theorems/0ddce4ae-8289-4894-92df-0c5f50a73773
-- title:
--   Csg: ids Unif Q mem
-- statement:
--   The Csg construction uses the ids Unif Q mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/IntrusionDetectionReach.lean#L101-L102
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/IntrusionDetectionReach.lean#L101-L102

import Definitions.hex_55.hex_95.Def_Csg_IntrusionDetection
import Definitions.hex_6f.hex_d8.Def_Csg_ReachCertificate
import Definitions.hex_4d.hex_11.Def_Csg_IntrusionDetectionReach
set_option autoImplicit true
open Csg

theorem Csg.idsUnifQ_mem : idsUnifQ ∈ stdSimplex ℝ AttackAction := by sorry
