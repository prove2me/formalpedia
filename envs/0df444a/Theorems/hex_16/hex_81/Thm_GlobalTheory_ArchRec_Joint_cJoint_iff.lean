-- Prove2me | Theorems.hex_16.hex_81.Thm_GlobalTheory_ArchRec_Joint_cJoint_iff
-- name    : GlobalTheory.ArchRec.Joint.cJoint_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:24:20.307906+00:00
-- url     : https://prove2.me/theorems/16819f22-16b1-5d65-bd0f-be33dfc8332a
-- title:
--   Joint: c Joint iff
-- statement:
--   The Joint construction uses the c Joint iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockModelJointHarmonicsFormNormalisationUniquene.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockModelJointHarmonicsFormNormalisationUniquene.lean#L121-L141

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_ef.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelJointHarmonicsFormNormalisationUniquene
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MvPolynomial Matrix
open GlobalTheory.ArchRec GlobalTheory.FockDeg GlobalTheory.FockAlg.HarmStable
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Joint
variable {p q r s : ℕ}

theorem GlobalTheory.ArchRec.Joint.cJoint_iff (X : ProvA) (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ) (Φ : Pol p q r s) :
    CJoint (fockAct1 p q r s) (fockAct2 p q r s) μ μ' Φ ↔
      Φ ∈ (X.fock p q r s).J ∧ IsHW (fockAct1 p q r s) μ Φ ∧ IsHW (fockAct2 p q r s) μ' Φ := by sorry
