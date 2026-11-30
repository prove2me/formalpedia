-- Prove2me | Theorems.hex_45.hex_89.Thm_GlobalTheory_Proof_QuotientLengthInfimum_div_le_iff_lengths
-- name    : GlobalTheory.Proof.QuotientLengthInfimum.div_le_iff_lengths
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:19:41.343261+00:00
-- url     : https://prove2.me/theorems/45890bb3-54d7-56cd-be5e-d48c1ee82570
-- title:
--   Quotient Length Infimum: div le iff lengths
-- statement:
--   The Quotient Length Infimum construction uses the div le iff lengths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TieConclusion.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TieConclusion.lean#L34-L40

import Mathlib
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SelmerSumLargePrime
import Definitions.hex_4e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TieConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.QuotientLengthInfimum
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Proof.QuotientLengthInfimum.div_le_iff_lengths (e c s h v q : ℕ∞) (he0 : e ≠ 0) (he : e ≠ ⊤) :
    ((c : ℝ≥0∞) / (e : ℝ≥0∞) ≤ (s : ℝ≥0∞) / (e : ℝ≥0∞) + (h : ℝ≥0∞) + (v : ℝ≥0∞) + (q : ℝ≥0∞) / (e : ℝ≥0∞)) ↔
      c ≤ s + e * h + e * v + q := by sorry
