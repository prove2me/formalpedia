-- Prove2me | Theorems.hex_0a.hex_22.Thm_GlobalTheory_CplPt_seamGL_int
-- name    : GlobalTheory.CplPt.seamGL_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:04:49.210559+00:00
-- url     : https://prove2.me/theorems/0a228ab7-7200-5a6a-a0ec-bad1f4bb9dbf
-- title:
--   Cpl Pt: seam GL int
-- statement:
--   The Cpl Pt construction uses the seam GL int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L141-L153

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory.TopStep Formalism.L2.Forms Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.CplPt
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CplPt.seamGL_int {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} (k : GLint X.E n P) (a b : Fin n) :
    IntAt (seamP s P) (((seamGL s k.1 : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b) ∧
      IntAt (seamP s P) ((((seamGL s k.1)⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b) := by sorry
