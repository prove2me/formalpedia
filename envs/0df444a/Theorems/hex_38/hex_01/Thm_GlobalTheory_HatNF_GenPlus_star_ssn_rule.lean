-- Prove2me | Theorems.hex_38.hex_01.Thm_GlobalTheory_HatNF_GenPlus_star_ssn_rule
-- name    : GlobalTheory.HatNF.GenPlus.star_ssn_rule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:54.708045+00:00
-- url     : https://prove2.me/theorems/38014f96-498d-5f59-9a85-27b51f9d79a7
-- title:
--   Gen Plus: star ssn rule
-- statement:
--   The Gen Plus construction uses the star ssn rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L104-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L104-L145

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
variable [StarModule ℂ A]

theorem GlobalTheory.HatNF.GenPlus.star_ssn_rule (h : HatHyp d) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) (y : ℂ) :
    d.L.Ahat y * star (ssn d l) = star (ssn d l) * d.L.Ahat (y + 1) ∧
      d.L.R0 y * star (ssn d l) = star (ssn d l) * d.L.R0 (y + 1) := by sorry
