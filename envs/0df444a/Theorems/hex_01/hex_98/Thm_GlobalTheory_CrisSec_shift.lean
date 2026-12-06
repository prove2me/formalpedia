-- Prove2me | Theorems.hex_01.hex_98.Thm_GlobalTheory_CrisSec_shift
-- name    : GlobalTheory.CrisSec.shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:49:32.556608+00:00
-- url     : https://prove2.me/theorems/01986da1-6e4b-50e4-8b73-b04e29b38f68
-- title:
--   Cris Sec: shift
-- statement:
--   The Cris Sec construction uses the shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L148-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L148-L183

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CrisSec
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.CrisSec.shift {l : ℕ} (hl : ∀ x : R, (l : R) * x = 0 → x = 0) (hc : IsAdicComplete (Ideal.span {(l : R)}) R)
    (N n₀ : ℕ) (u : R) (T : ℕ → Matrix (Fin d) (Fin d) R)
    (h : ∀ n, n₀ ≤ n → ∃ H, T (n + 1) - (l : R) ^ (2 * N) • T n = ((l : R) ^ ((2 * N + 1) * (n + 1)) * u) • H) :
    ∃ (S : Matrix (Fin d) (Fin d) R) (Sf : ℕ → Matrix (Fin d) (Fin d) R),
      (∀ j, ((l : R) ^ (2 * N)) ^ j • Sf j = T (n₀ + j)) ∧ (∀ j, ∃ Z, S - Sf j = (l : R) ^ j • Z) ∧
      ∃ Y, S - Sf 0 = u • Y := by sorry
