-- Prove2me | Theorems.hex_1a.hex_0d.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_maximalIdeal_eq
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.maximalIdeal_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:19.265297+00:00
-- url     : https://prove2.me/theorems/1a0d4328-85ec-520f-b263-15ee1271c963
-- title:
--   etale Colimit: maximal Ideal eq
-- statement:
--   The etale Colimit construction uses the maximal Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L363-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L363-L365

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

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.maximalIdeal_eq : maximalIdeal (etaleColimit R K) = RingHom.ker toK := by sorry
