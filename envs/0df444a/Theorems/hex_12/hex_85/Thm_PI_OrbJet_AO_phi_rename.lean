-- Prove2me | Theorems.hex_12.hex_85.Thm_PI_OrbJet_AO_phi_rename
-- name    : PI.OrbJet.AO.phi_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:23.028201+00:00
-- url     : https://prove2.me/theorems/1285791b-5290-53f6-8a2d-e873a589831e
-- title:
--   AO: phi rename
-- statement:
--   The AO construction uses the phi rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L37-L40

import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
variable {σ τ υ : Type*}

theorem PI.OrbJet.AO.phi_rename [Finite σ] [Finite τ] (e : σ ↪ τ) (c : ℂ_[p]) (f : MvPowerSeries σ ℂ_[p]) :
    subst (phiA p c) (rename e f) = rename e (subst (phiA p c) f) := by sorry
