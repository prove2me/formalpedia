-- Prove2me | Theorems.hex_23.hex_0b.Thm_GlobalTheory_Core_Int_Model_per_add
-- name    : GlobalTheory.Core.Int.Model.per_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:19.612691+00:00
-- url     : https://prove2.me/theorems/230b1cca-3009-5212-bc30-bb84aacdcaf4
-- title:
--   Model: per add
-- statement:
--   The Model construction uses the per add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AdmissiblePeriodOfPeriodInt.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AdmissiblePeriodOfPeriodInt.lean#L137-L141

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.Model
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
variable {D}

theorem GlobalTheory.Core.Int.Model.per_add (φ ψ : (D.div.Nu u).V) (F : D.what₂.Amb D.what₂.mu0) :
    D.what₂.perCol u D.what₂.mu0 (D.jN u (φ + ψ)) F =
      D.what₂.perCol u D.what₂.mu0 (D.jN u φ) F + D.what₂.perCol u D.what₂.mu0 (D.jN u ψ) F := by sorry
