-- Prove2me | Theorems.hex_04.hex_1e.Thm_GlobalTheory_PolarU_isCompact_Kset
-- name    : GlobalTheory.PolarU.isCompact_Kset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:10.570419+00:00
-- url     : https://prove2.me/theorems/041e5e69-b228-5c69-8225-3b1456a902cd
-- title:
--   Polar U: is Compact Kset
-- statement:
--   The Polar U construction uses the is Compact Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCompactDetSqrtCoverMaxCompact.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCompactDetSqrtCoverMaxCompact.lean#L20-L31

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

theorem GlobalTheory.PolarU.isCompact_Kset : ∀ (p q : ℕ) (T : GrpData p q), IsCompact T.Kset := by sorry
