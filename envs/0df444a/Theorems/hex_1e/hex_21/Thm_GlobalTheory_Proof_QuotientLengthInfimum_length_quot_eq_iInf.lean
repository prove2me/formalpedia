-- Prove2me | Theorems.hex_1e.hex_21.Thm_GlobalTheory_Proof_QuotientLengthInfimum_length_quot_eq_iInf
-- name    : GlobalTheory.Proof.QuotientLengthInfimum.length_quot_eq_iInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:19:27.555755+00:00
-- url     : https://prove2.me/theorems/1e2196a5-3d05-5c1c-bcf3-dbe3f853ad1f
-- title:
--   Quotient Length Infimum: length quot eq i Inf
-- statement:
--   The Quotient Length Infimum construction uses the length quot eq i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TieConclusion.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TieConclusion.lean#L14-L24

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

theorem GlobalTheory.Proof.QuotientLengthInfimum.length_quot_eq_iInf {O : Type} [CommRing O] [IsPrincipalIdealRing O] (I : Ideal O) :
    Module.length O (O ⧸ I) = ⨅ x ∈ I, Module.length O (O ⧸ Ideal.span {x}) := by sorry
