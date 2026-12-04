-- Prove2me | Theorems.hex_47.hex_e8.Thm_GlobalTheory_NL_EvdR_exists_ev_tied
-- name    : GlobalTheory.NL.EvdR.exists_ev_tied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:24.543885+00:00
-- url     : https://prove2.me/theorems/47e8d4ef-7a2f-5e7f-90b2-92a1481cc111
-- title:
--   Evd R: exists ev tied
-- statement:
--   The Evd R construction uses the exists ev tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L297-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L297-L306

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.EvdR

theorem GlobalTheory.NL.EvdR.exists_ev_tied (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K LL : FinExt l) (s : ℕ) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) :
    ∃ ev : PowerSeries ↥LL.1 →+* P.R.BdR,
      (∀ (f : PowerSeries ↥LL.1) (M : ℕ),
        ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * tS P s ^ k ∈ (P.PD K).Fil (M : ℤ)) ∧
      (∀ (f : PowerSeries ↥LL.1) (M : ℕ), ev f ∈ (P.PD K).Fil (M : ℤ) ↔ PowerSeries.X ^ M ∣ f) ∧
      IsUnit (tS P s) ∧
      (∀ (a : ℤ) (b : P.R.BdR), tS P s * b ∈ (P.PD K).Fil (a + 1) ↔ b ∈ (P.PD K).Fil a) ∧
      ∀ b : P.R.BdR, (∀ a : ℤ, b ∈ (P.PD K).Fil a) → b = 0 := by sorry
