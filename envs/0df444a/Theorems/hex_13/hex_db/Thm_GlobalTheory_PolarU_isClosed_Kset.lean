-- Prove2me | Theorems.hex_13.hex_db.Thm_GlobalTheory_PolarU_isClosed_Kset
-- name    : GlobalTheory.PolarU.isClosed_Kset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:30:50.203331+00:00
-- url     : https://prove2.me/theorems/13dbb95c-5ea5-41a7-b504-df343839e86b
-- title:
--   Polar U: is Closed Kset
-- statement:
--   The Polar U construction uses the is Closed Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCompactDetSqrtCoverMaxCompact.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCompactDetSqrtCoverMaxCompact.lean#L11-L18

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactDetSqrtCoverMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU

theorem GlobalTheory.PolarU.isClosed_Kset {p q : ℕ} (T : GrpData p q) : IsClosed T.Kset := by sorry
