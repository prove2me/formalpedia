-- Prove2me | Theorems.hex_1f.hex_8e.Thm_GlobalTheory_PeriodQuot_galois_periodRatio_mem_unramified
-- name    : GlobalTheory.PeriodQuot.galois_periodRatio_mem_unramified
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:35.598722+00:00
-- url     : https://prove2.me/theorems/1f8ec524-9455-5083-8943-ab8b359be0e6
-- title:
--   Period Quot: galois period Ratio mem unramified
-- statement:
--   The Period Quot construction uses the galois period Ratio mem unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisPeriodRatioMemUnramified.lean#L31-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisPeriodRatioMemUnramified.lean#L31-L110

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_9d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFilStatement
import Definitions.hex_ba.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvMemDeRhamFilNegOfExactDegreeStatement
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisPeriodRatioMemUnramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
open GlobalTheory GlobalTheory.PeriodQuot

theorem GlobalTheory.PeriodQuot.galois_periodRatio_mem_unramified : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (x : P.R.B), IsUnit x → (⇑P.φB)^[finrank ℚ_[l] ↥(K0 K)] x = (l : P.R.B) * x → P.ιB x ∈ (P.PD K).Fil 1 → P.ιB x ∉ (P.PD K).Fil 2 → (∀ j : ℕ, 0 < j → j < finrank ℚ_[l] ↥(K0 K) → P.ιB ((⇑P.φB)^[j] x) ∈ (P.PD K).Fil 0 ∧ P.ιB ((⇑P.φB)^[j] x) ∉ (P.PD K).Fil 1) → ∀ g : ↥(GK K), ∃ a : ↥(K0 K), P.actQ (g : GQ l) x = algebraMap ↥(K0 K) P.R.B a * x := by sorry
