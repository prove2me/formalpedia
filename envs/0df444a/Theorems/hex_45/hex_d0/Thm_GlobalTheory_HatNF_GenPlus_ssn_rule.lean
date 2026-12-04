-- Prove2me | Theorems.hex_45.hex_d0.Thm_GlobalTheory_HatNF_GenPlus_ssn_rule
-- name    : GlobalTheory.HatNF.GenPlus.ssn_rule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:14:06.224774+00:00
-- url     : https://prove2.me/theorems/45d09054-8ef7-523b-9f41-a6f88405b4d8
-- title:
--   Gen Plus: ssn rule
-- statement:
--   The Gen Plus construction uses the ssn rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L48-L56

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.GenPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : M.Par} {d : Q.NFData P A}

theorem GlobalTheory.HatNF.GenPlus.ssn_rule (h : HatHyp d) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) (y : ℂ) :
    d.L.Ahat y * ssn d l = ssn d l * d.L.Ahat (y - 1) ∧ d.L.R0 y * ssn d l = ssn d l * d.L.R0 (y - 1) := by sorry
