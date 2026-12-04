-- Prove2me | Theorems.hex_09.hex_c2.Thm_GlobalTheory_PMon_Inhab_fixed_frob
-- name    : GlobalTheory.PMon.Inhab.fixed_frob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:39.503074+00:00
-- url     : https://prove2.me/theorems/09c2acde-9920-512e-8493-0e0aecb3fa7b
-- title:
--   Inhab: fixed frob
-- statement:
--   The Inhab construction uses the fixed frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAdmissibleSemistable.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAdmissibleSemistable.lean#L15-L30

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Inhab
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
include P

theorem GlobalTheory.PMon.Inhab.fixed_frob (c : ↥(MaximalUnramifiedExtension l)) (hc : frobUr l c = c) : ∃ q : ℚ_[l], algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) q = c := by sorry
