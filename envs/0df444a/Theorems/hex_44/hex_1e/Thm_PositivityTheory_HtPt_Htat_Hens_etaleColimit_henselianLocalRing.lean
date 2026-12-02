-- Prove2me | Theorems.hex_44.hex_1e.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_henselianLocalRing
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.henselianLocalRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:18.974244+00:00
-- url     : https://prove2.me/theorems/441ed38c-e49d-5f42-9652-05c4bb8455dd
-- title:
--   etale Colimit: henselian Local Ring
-- statement:
--   The etale Colimit construction uses the henselian Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L384-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L384-L411

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.henselianLocalRing (hK : Function.Surjective (toK : etaleColimit R K →+* K)) :
    HenselianLocalRing (etaleColimit R K) := by sorry
