-- Prove2me | Theorems.hex_1d.hex_20.Thm_GlobalTheory_SpanRing_exists_denom_span_frac
-- name    : GlobalTheory.SpanRing.exists_denom_span_frac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:07:18.062982+00:00
-- url     : https://prove2.me/theorems/1d20d5c7-60b5-5e65-9d5c-935baf816910
-- title:
--   Span Ring: exists denom span frac
-- statement:
--   The Span Ring construction uses the exists denom span frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeckeSpanCorrectionDistinctEigenvalues.lean#L38-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeckeSpanCorrectionDistinctEigenvalues.lean#L38-L69

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_bf.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImageStatement
import Definitions.hex_47.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSubmoduleAllCharpolySeparableStatement
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSpanCornerSeparableStatement
import Definitions.hex_d7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeSpanCorrectionDistinctEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanRing
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices Polynomial

theorem GlobalTheory.SpanRing.exists_denom_span_frac {Γ A : Type} [CommRing A] [IsDomain A] {n : ℕ}
    (σ : Γ → Matrix (Fin n) (Fin n) A) {m : Matrix (Fin n) (Fin n) (FractionRing A)}
    (hm : m ∈ Submodule.span (FractionRing A) (Set.range fun g => (σ g).map (toFr A))) :
    ∃ d : A, d ≠ 0 ∧ ∃ w ∈ Submodule.span A (Set.range σ), w.map (toFr A) = toFr A d • m := by sorry
