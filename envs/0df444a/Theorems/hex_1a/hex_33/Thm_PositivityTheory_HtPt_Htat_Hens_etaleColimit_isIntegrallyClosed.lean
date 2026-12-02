-- Prove2me | Theorems.hex_1a.hex_33.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_isIntegrallyClosed
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:39.683865+00:00
-- url     : https://prove2.me/theorems/1a3368df-f597-5dbe-83b8-fe4f36c2a4b3
-- title:
--   etale Colimit: is Integrally Closed
-- statement:
--   The etale Colimit construction uses the is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L189-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L189-L207

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.isIntegrallyClosed : IsIntegrallyClosed (etaleColimit R K) := by sorry
