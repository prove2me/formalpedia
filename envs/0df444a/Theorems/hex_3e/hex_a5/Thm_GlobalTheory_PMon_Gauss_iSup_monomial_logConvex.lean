-- Prove2me | Theorems.hex_3e.hex_a5.Thm_GlobalTheory_PMon_Gauss_iSup_monomial_logConvex
-- name    : GlobalTheory.PMon.Gauss.iSup_monomial_logConvex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:49:09.112092+00:00
-- url     : https://prove2.me/theorems/3ea50c02-9db8-576e-9ed2-1fec1c2c5730
-- title:
--   Gauss: i Sup monomial log Convex
-- statement:
--   The Gauss construction uses the i Sup monomial log Convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonomialLtOfBoundedIntervalEnds.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonomialLtOfBoundedIntervalEnds.lean#L14-L35

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_25.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonomialLtOfBoundedIntervalEnds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open Filter Topology
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.iSup_monomial_logConvex (c : ℕ → ℝ) (h0 : ∀ n, 0 ≤ c n) (h1 : ∀ n, c n ≤ 1)
    {ρ₁ ρ₂ t : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hρ₁1 : ρ₁ ≤ 1) (hρ₂1 : ρ₂ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (⨆ n, c n * (ρ₁ ^ t * ρ₂ ^ (1 - t)) ^ n) ≤
      (⨆ n, c n * ρ₁ ^ n) ^ t * (⨆ n, c n * ρ₂ ^ n) ^ (1 - t) := by sorry
