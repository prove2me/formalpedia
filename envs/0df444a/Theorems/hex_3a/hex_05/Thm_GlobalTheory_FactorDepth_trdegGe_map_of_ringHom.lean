-- Prove2me | Theorems.hex_3a.hex_05.Thm_GlobalTheory_FactorDepth_trdegGe_map_of_ringHom
-- name    : GlobalTheory.FactorDepth.trdegGe_map_of_ringHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:19.382127+00:00
-- url     : https://prove2.me/theorems/3a05605a-359d-51a6-b226-d2a4eb5d10f0
-- title:
--   Factor Depth: trdeg Ge map of ring Hom
-- statement:
--   The Factor Depth construction uses the trdeg Ge map of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrPointLifting.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrPointLifting.lean#L9-L18

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.FactorDepth

theorem GlobalTheory.FactorDepth.trdegGe_map_of_ringHom {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {n : ℕ} (h : TrdegGe k n) :
    TrdegGe k' n := by sorry
