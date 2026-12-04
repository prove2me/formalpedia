-- Prove2me | Theorems.hex_18.hex_b7.Thm_PositivityTheory_RL_Fock_Heis_fderiv_D
-- name    : PositivityTheory.RL.Fock.Heis.fderiv_D
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:54.324051+00:00
-- url     : https://prove2.me/theorems/18b7c865-9d81-52df-a6c6-2a996303676f
-- title:
--   Heis: fderiv D
-- statement:
--   The Heis construction uses the fderiv D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L326-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L326-L340

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)

theorem PositivityTheory.RL.Fock.Heis.fderiv_D (c : L → ℂ) (f : 𝓢(V, ℂ)) (x y : V) :
    fderiv ℝ (H.D c f) x y = fderiv ℝ (fderiv ℝ f) x y (H.v c) -
      2 * Real.pi * I * ((H.lam c y : ℝ) * f x + (H.lam c x : ℝ) * fderiv ℝ f x y) := by sorry
