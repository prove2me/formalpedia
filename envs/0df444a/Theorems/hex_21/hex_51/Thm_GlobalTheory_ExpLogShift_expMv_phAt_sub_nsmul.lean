-- Prove2me | Theorems.hex_21.hex_51.Thm_GlobalTheory_ExpLogShift_expMv_phAt_sub_nsmul
-- name    : GlobalTheory.ExpLogShift.expMv_phAt_sub_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:11:02.14369+00:00
-- url     : https://prove2.me/theorems/21510721-6f99-5991-846b-958d2792c425
-- title:
--   Exp Log Shift: exp Mv ph At sub nsmul
-- statement:
--   The Exp Log Shift construction uses the exp Mv ph At sub nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpMvPhiSeriesSubNsmulEqDiv.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpMvPhiSeriesSubNsmulEqDiv.lean#L14-L51

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvPhiSeriesSubNsmulEqDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.ExpLogShift
open MvPowerSeries

theorem GlobalTheory.ExpLogShift.expMv_phAt_sub_nsmul : ∀ (p : ℕ) [Fact p.Prime] (g : GL3Theta.G1 p) (h : PowerSeries ℂ_[p]) (n : ℕ), PowerSeries.constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1 → PowerSeries.constantCoeff h = 0 → MvPowerSeries.constantCoeff ((g.phAt h : MvPowerSeries Unit ℂ_[p]) - MvPowerSeries.C (n : ℂ_[p]) * g.phAt (GL3Theta.Xv ())) = 0 ∧ expMv ((g.phAt h : MvPowerSeries Unit ℂ_[p]) - MvPowerSeries.C (n : ℂ_[p]) * g.phAt (GL3Theta.Xv ())) = ((PowerSeries.subst h (ePhi1 g.lam g.abelian₂ g.C g.wq))⁻¹ * ePhi1 g.lam g.abelian₂ g.C g.wq ^ n : PowerSeries ℂ_[p]) := by sorry
