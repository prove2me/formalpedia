-- Prove2me | Theorems.hex_16.hex_5a.Thm_GlobalTheory_CrZero_eq_zero_of_forall_dvd
-- name    : GlobalTheory.CrZero.eq_zero_of_forall_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:05:47.312764+00:00
-- url     : https://prove2.me/theorems/165a676b-9249-58dd-98e5-54ee8773c59d
-- title:
--   Cr Zero: eq zero of forall dvd
-- statement:
--   The Cr Zero construction uses the eq zero of forall dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisFrobeniusMatrixEqZeroOfDvd.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisFrobeniusMatrixEqZeroOfDvd.lean#L23-L27

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_68.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusPropertiesStatement
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventuallyStatement
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFrobeniusMatrixEqZeroOfDvd
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd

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
open GlobalTheory GlobalTheory.CrZero

theorem GlobalTheory.CrZero.eq_zero_of_forall_dvd {A : Type*} [CommRing A] (p : A)
    (hH : IsHausdorff (Ideal.span {p}) A) (x : A) (h : ∀ M : ℕ, p ^ M ∣ x) : x = 0 := by sorry
