-- Prove2me | Theorems.hex_17.hex_d4.Thm_GlobalTheory_SeriesSupportTest_exists_acts
-- name    : GlobalTheory.SeriesSupportTest.exists_acts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:18:23.181051+00:00
-- url     : https://prove2.me/theorems/17d40b9e-1275-5bc8-a0e0-efb80d8f1dac
-- title:
--   Series Support Test: exists acts
-- statement:
--   The Series Support Test construction uses the exists acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L68-L86

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem GlobalTheory.SeriesSupportTest.exists_acts (D : D7) {V : Type} [AddCommGroup V] [Module ℂ V]
    (cen : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] Module.End ℂ V)
    (k : Fin 2) (v : D.nd.PlG k) (F : V) (hF : F ≠ 0) :
    ∃ f, cen ⟨_, atPlace_central D k v _ (D.ntypes.eSer_central k f)⟩ F ≠ 0 := by sorry
