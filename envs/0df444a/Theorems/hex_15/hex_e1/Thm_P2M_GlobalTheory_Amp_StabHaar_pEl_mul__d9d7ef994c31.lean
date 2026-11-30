-- Prove2me | Theorems.hex_15.hex_e1.Thm_P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31
-- name    : P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:18.13575+00:00
-- url     : https://prove2.me/theorems/15e15d4f-6a02-494f-a5d6-095466c394d1
-- title:
--   P2 M Global Theory Amp Stab Haar p El mul  d9d7ef994c31: P2 M Global Theory Amp Stab Haar p El mul  d9d7ef994c31
-- statement:
--   The P2 M Global Theory Amp Stab Haar p El mul  d9d7ef994c31 construction uses the P2 M Global Theory Amp Stab Haar p El mul  d9d7ef994c31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L264-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L264-L269

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}

theorem P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31 (y y' : Amb k r) :
    pEl k r y.1 y.2 * pEl k r y'.1 y'.2 = pEl k r (y.1 + y'.1) (y.2 + y'.2 + hm y.1 y'.1) := by sorry

alias «GlobalTheory».«Amp».«StabHaar».«pEl_mul'» := P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31
