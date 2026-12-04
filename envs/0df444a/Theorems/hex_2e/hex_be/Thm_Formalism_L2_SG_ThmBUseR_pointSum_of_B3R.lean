-- Prove2me | Theorems.hex_2e.hex_be.Thm_Formalism_L2_SG_ThmBUseR_pointSum_of_B3R
-- name    : Formalism.L2.SG.ThmBUseR.pointSum_of_B3R
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:55:19.473757+00:00
-- url     : https://prove2.me/theorems/2ebe407e-8acf-59f8-b909-06753a8ab848
-- title:
--   Thm BUse R: point Sum of B3 R
-- statement:
--   The Thm BUse R construction uses the point Sum of B3 R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmBUseR.lean#L57-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmBUseR.lean#L57-L120

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUseR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmBUseR
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
  {Cl Nu : Type} (N : PN.NGData τ D.host.E D.R.rS Cl Nu)

theorem Formalism.L2.SG.ThmBUseR.pointSum_of_B3R {Ch Cg Cb : ℝ} {T T' A : ℕ} {b TB : ℝ} (hB3 : theoremBRotated D (A : ℝ) Ch Cg Cb)
    (hJ0 : ∀ γ, 0 ≤ N.jacobianSquareBound γ) (hTB : 0 ≤ TB) (h : TiesR X N Ch Cg T T' b A Cb TB) :
    PN.PointSumInput X N (A * (D.R.rS + 1) ^ 2) TB := by sorry
