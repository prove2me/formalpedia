-- Prove2me | Theorems.hex_48.hex_ae.Thm_GlobalTheory_GalStep_galOD_crisToOD
-- name    : GlobalTheory.GalStep.galOD_crisToOD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:55.139652+00:00
-- url     : https://prove2.me/theorems/48aee81e-ec71-58e7-95f0-705b4a35099c
-- title:
--   Gal Step: gal OD cris To OD
-- statement:
--   The Gal Step construction uses the gal OD cris To OD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L17-L24

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_3b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HatOfInvariantSeries
import Definitions.hex_08.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddCrisToOD
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdOfForallNearOD
import Definitions.hex_da.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorFormulaPiInvPrimeModEisensteinPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]

theorem GlobalTheory.GalStep.galOD_crisToOD (g : GQ l) (x : OCr l O) :
    galOD O g (crisToOD l O x) = crisToOD l O (galOCr O g x) := by sorry
