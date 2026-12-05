-- Prove2me | Theorems.hex_1c.hex_df.Thm_PositivityTheory_RL_Fock_pderiv_rest
-- name    : PositivityTheory.RL.Fock.pderiv_rest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:44.54961+00:00
-- url     : https://prove2.me/theorems/1cdf1aa1-8fc5-57bd-8cc0-a7b1087839b7
-- title:
--   Fock: pderiv rest
-- statement:
--   The Fock construction uses the pderiv rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L271-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L271-L276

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
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}

theorem PositivityTheory.RL.Fock.pderiv_rest (P : W → MvPolynomial N ℂ) (w : W) (l : N) :
    pderiv (w, l) (∏ w' ∈ Finset.univ.erase w, rename (Prod.mk w') (P w')) = 0 := by sorry
