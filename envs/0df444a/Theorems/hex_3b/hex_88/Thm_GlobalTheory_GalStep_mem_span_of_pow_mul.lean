-- Prove2me | Theorems.hex_3b.hex_88.Thm_GlobalTheory_GalStep_mem_span_of_pow_mul
-- name    : GlobalTheory.GalStep.mem_span_of_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:35.660723+00:00
-- url     : https://prove2.me/theorems/3b8859d0-a784-599d-b249-d1f8a59c6a8f
-- title:
--   Gal Step: mem span of pow mul
-- statement:
--   The Gal Step construction uses the mem span of pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanOfPowMul.lean#L128-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanOfPowMul.lean#L128-L139

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep

theorem GlobalTheory.GalStep.mem_span_of_pow_mul {R : Type} [CommRing R] {d : R} (hd : ∀ y : R, d * y = 0 → y = 0) (p n : ℕ) {y : R}
    (h : d ^ p * y ∈ Ideal.span {d ^ (p + n)}) : y ∈ Ideal.span {d ^ n} := by sorry
