-- Prove2me | Theorems.hex_05.hex_9b.Thm_GlobalTheory_PicDiv_DeformZerosHasse_cc_subst
-- name    : GlobalTheory.PicDiv.DeformZerosHasse.cc_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:16.825566+00:00
-- url     : https://prove2.me/theorems/059b66df-f110-42b4-887b-60e93b950b89
-- title:
--   Deform Zeros Hasse: cc subst
-- statement:
--   The Deform Zeros Hasse construction uses the cc subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CcSubst.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CcSubst.lean#L33-L35

import Mathlib
import Definitions.hex_c0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolution
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.DeformZerosHasse
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]

theorem GlobalTheory.PicDiv.DeformZerosHasse.cc_subst (φ a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (φ.subst a : PowerSeries k) = PowerSeries.constantCoeff φ := by sorry
