-- Prove2me | Theorems.hex_20.hex_07.Thm_P2M_GlobalTheory_MemLoc_FilPrincipal_eval__eq_zero_iff_c47c6346f843
-- name    : P2M_GlobalTheory_MemLoc_FilPrincipal_eval__eq_zero_iff_c47c6346f843
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:40:53.296338+00:00
-- url     : https://prove2.me/theorems/2007f545-5af8-5e5a-b715-c697628dba2e
-- title:
--   P2 M Global Theory Mem Loc Fil Principal eval  eq zero iff c47c6346f843: P2 M Global Theory Mem Loc Fil Principal eval  eq zero iff c47c6346f843
-- statement:
--   The P2 M Global Theory Mem Loc Fil Principal eval  eq zero iff c47c6346f843 construction uses the P2 M Global Theory Mem Loc Fil Principal eval  eq zero iff c47c6346f843 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L16-L26

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjectiveStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilPrincipal
variable {R : Type} [CommRing R] {I : Ideal R} {a : R}

theorem P2M_GlobalTheory_MemLoc_FilPrincipal_eval__eq_zero_iff_c47c6346f843 (h : I = Ideal.span {a}) (n : ℕ) (y : AdicCompletion I R) :
    AdicCompletion.evalₐ I n y = 0 ↔ algebraMap R (AdicCompletion I R) a ^ n ∣ y := by sorry

alias «GlobalTheory».«MemLoc».«FilPrincipal».«evalₐ_eq_zero_iff» := P2M_GlobalTheory_MemLoc_FilPrincipal_eval__eq_zero_iff_c47c6346f843
