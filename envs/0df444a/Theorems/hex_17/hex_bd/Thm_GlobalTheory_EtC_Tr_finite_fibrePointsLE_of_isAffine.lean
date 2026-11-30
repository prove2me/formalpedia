-- Prove2me | Theorems.hex_17.hex_bd.Thm_GlobalTheory_EtC_Tr_finite_fibrePointsLE_of_isAffine
-- name    : GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:43.513213+00:00
-- url     : https://prove2.me/theorems/17bd7194-7720-5989-b4f9-22878cb72dc6
-- title:
--   Tr: finite fibre Points LE of is Affine
-- statement:
--   The Tr construction uses the finite fibre Points LE of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine.lean#L47-L60

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [IsAffine X],
    ∃ n, GlobalTheory.EtC.Tr.FibrePointsLE f n := by sorry
