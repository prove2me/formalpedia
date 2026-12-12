-- Prove2me | Theorems.hex_07.hex_2f.Thm_GlobalTheory_CMSpan_conjugate_ne_self
-- name    : GlobalTheory.CMSpan.conjugate_ne_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:06.662159+00:00
-- url     : https://prove2.me/theorems/072f75cd-6946-570a-98d8-bb135c943a00
-- title:
--   CMSpan: conjugate ne self
-- statement:
--   The CMSpan construction uses the conjugate ne self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L25-L27

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageSpansReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMSpan
open ComplexConjugate

theorem GlobalTheory.CMSpan.conjugate_ne_self {E : Type} [Field E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    ComplexEmbedding.conjugate σ ≠ σ := by sorry
