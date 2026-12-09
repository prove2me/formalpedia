-- Prove2me | Theorems.hex_10.hex_c9.Thm_GlobalTheory_TorRef_glueSt
-- name    : GlobalTheory.TorRef.glueSt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:48:49.80349+00:00
-- url     : https://prove2.me/theorems/10c93858-9458-576b-ac74-79a367f640d3
-- title:
--   Tor Ref: glue St
-- statement:
--   The Tor Ref construction uses the glue St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlueSt.lean#L8-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlueSt.lean#L8-L52

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_85.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.glueSt : GlueSt := by sorry
