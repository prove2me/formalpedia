-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBCovN.covWinN_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:00.995666+00:00
-- url     : https://prove2.me/submissions/d390fd7a-533c-4a35-8a30-6e24e33fcbe3

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Theorems.hex_4b.hex_59.Thm_Formalism_L2_SG_Pf_LoopBCovN_rdE_ge_one
import Theorems.hex_f8.hex_81.Thm_Formalism_L2_SG_Pf_LoopBCovN_covWinN_of
import Theorems.hex_fa.hex_06.Thm_Formalism_L2_SG_Pf_LoopBCovN_log_rd_le
import Theorems.hex_34.hex_68.Thm_Formalism_L2_SG_Pf_LoopBCovN_eN_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBCovN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LoopBCovN
theorem _root_.solution (hF : CovNFormula) {D : D7} {X : HidaSetting D} {Y : Full X} (C : Choice X 1) (large₂ : SizeData₂ D)
    (hS : Formalism.MainNotions.SizesAt large₂) {C1 : ℝ} (hC1 : 1 / 144 ≤ C1) (u u' : D.what₂.Word) :
    LoopTerm.CovWinN (Y := Y) C large₂ C1 u u' := by
  have hv := rdE_ge_one D
  have hl0 : 0 ≤ Real.log (2 * D.host.v) := Real.log_nonneg hv
  have hl := log_rd_le large₂ hS
  have he := eN_le D
  have hb : 0 ≤ Real.log large₂.sc.b := by linarith
  have hm : 0 ≤ (D.R.m : ℝ) ^ 2 := by positivity
  refine covWinN_of hF C large₂ (by linarith) ?_ u u'
  calc eN D * Real.log (2 * D.host.v) ≤ ((D.R.m : ℝ) ^ 2 / 2) * (Real.log large₂.sc.b / 72) :=
        mul_le_mul he hl hl0 (by positivity)
    _ = 1 / 144 * (D.R.m : ℝ) ^ 2 * Real.log large₂.sc.b := by ring
    _ ≤ C1 * (D.R.m : ℝ) ^ 2 * Real.log large₂.sc.b := by
        apply mul_le_mul_of_nonneg_right _ hb
        exact mul_le_mul_of_nonneg_right hC1 hm
end Formalism.L2.SG.Pf.LoopBCovN
