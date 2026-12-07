-- Prove2me | Theorems.hex_18.hex_83.Thm_P2M_GlobalTheory_JacHom_symplOH_neg_left__c2f62a0ad03a
-- name    : P2M_GlobalTheory_JacHom_symplOH_neg_left__c2f62a0ad03a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:49:30.164396+00:00
-- url     : https://prove2.me/theorems/18833cc3-66be-585c-9300-d690bd49be5f
-- title:
--   P2 M Global Theory Jac Hom sympl OH neg left  c2f62a0ad03a: P2 M Global Theory Jac Hom sympl OH neg left  c2f62a0ad03a
-- statement:
--   The P2 M Global Theory Jac Hom sympl OH neg left  c2f62a0ad03a construction uses the P2 M Global Theory Jac Hom sympl OH neg left  c2f62a0ad03a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittExtensionHomMulEmbeddedAnisotropic.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittExtensionHomMulEmbeddedAnisotropic.lean#L100-L101

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JacHom
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {T : HSp D} {x : Mx D T.rank ρ}

theorem P2M_GlobalTheory_JacHom_symplOH_neg_left__c2f62a0ad03a {A B : HSp D} (a b : WO A B) : symplOH A B (-a) b = -symplOH A B a b := by sorry

alias «GlobalTheory».«JacHom».«symplOH_neg_left'» := P2M_GlobalTheory_JacHom_symplOH_neg_left__c2f62a0ad03a
