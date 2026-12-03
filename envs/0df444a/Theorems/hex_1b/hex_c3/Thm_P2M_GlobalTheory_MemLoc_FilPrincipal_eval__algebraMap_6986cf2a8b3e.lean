-- Prove2me | Theorems.hex_1b.hex_c3.Thm_P2M_GlobalTheory_MemLoc_FilPrincipal_eval__algebraMap_6986cf2a8b3e
-- name    : P2M_GlobalTheory_MemLoc_FilPrincipal_eval__algebraMap_6986cf2a8b3e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:41:02.814344+00:00
-- url     : https://prove2.me/theorems/1bc351af-67bf-5400-93c3-3570f411b06b
-- title:
--   P2 M Global Theory Mem Loc Fil Principal eval  algebra Map 6986cf2a8b3e: P2 M Global Theory Mem Loc Fil Principal eval  algebra Map 6986cf2a8b3e
-- statement:
--   The P2 M Global Theory Mem Loc Fil Principal eval  algebra Map 6986cf2a8b3e construction uses the P2 M Global Theory Mem Loc Fil Principal eval  algebra Map 6986cf2a8b3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L28-L30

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

theorem P2M_GlobalTheory_MemLoc_FilPrincipal_eval__algebraMap_6986cf2a8b3e (n : ℕ) (r : R) :
    AdicCompletion.evalₐ I n (algebraMap R (AdicCompletion I R) r) = Ideal.Quotient.mk _ r := by sorry

alias «GlobalTheory».«MemLoc».«FilPrincipal».«evalₐ_algebraMap» := P2M_GlobalTheory_MemLoc_FilPrincipal_eval__algebraMap_6986cf2a8b3e
