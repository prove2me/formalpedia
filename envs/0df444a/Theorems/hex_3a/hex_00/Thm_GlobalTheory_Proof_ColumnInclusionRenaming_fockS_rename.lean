-- Prove2me | Theorems.hex_3a.hex_00.Thm_GlobalTheory_Proof_ColumnInclusionRenaming_fockS_rename
-- name    : GlobalTheory.Proof.ColumnInclusionRenaming.fockS_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:11:08.724036+00:00
-- url     : https://prove2.me/theorems/3a000fdc-e341-53f9-89e9-75bd084516b2
-- title:
--   Column Inclusion Renaming: fock S rename
-- statement:
--   The Column Inclusion Renaming construction uses the fock S rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L13-L24

import Mathlib
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ExtensionSingularValues
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnInclusionRenaming
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Proof.ColumnInclusionRenaming.fockS_rename {σ τ : Type} {e : σ → τ} (he : Function.Injective e) (f g : MvPolynomial σ ℂ) :
    fockS (rename e f) (rename e g) = fockS f g := by sorry
