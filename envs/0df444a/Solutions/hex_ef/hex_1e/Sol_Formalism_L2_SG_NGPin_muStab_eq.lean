-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.muStab_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:32:33.011824+00:00
-- url     : https://prove2.me/submissions/9e3f52d9-4203-471f-a6ed-353bfc0f6749

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Theorems.hex_c4.hex_2f.Thm_Formalism_L2_SG_NGPin_pi_smul
import Theorems.hex_0b.hex_a4.Thm_Formalism_L2_SG_NGPin_sf_smul
import Theorems.hex_70.hex_9e.Thm_Formalism_BasicNotions_rdE_pos_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NGPin
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ muStab X w =
      K • Measure.pi (fun _ : InfinitePlace X.B.I.F => Measure.pi (fun _ : FreeE w => (volume : Measure ℂ))) := by
  set k : ℝ≥0∞ := ENNReal.ofReal (D.host.ka / (X.B.g : ℝ) / Real.pi) with hk
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hk0 : k ≠ 0 := by
    rw [hk, Ne, ENNReal.ofReal_eq_zero, not_le]
    have hrd := (Formalism.BasicNotions.rdE_pos_le D).1
    have hg : (0 : ℝ) < X.B.g := by
      rw [X.g_eq]
      have h0 := (D.host.g_prime 0).pos
      have h1 := (D.host.g_prime 1).pos
      exact_mod_cast Nat.mul_pos h0 h1
    unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
    positivity
  haveI : SigmaFinite (k • (volume : Measure ℂ)) := sf_smul _ hkt
  have hin : Measure.pi (fun _ : FreeE w => k • (volume : Measure ℂ)) =
      (∏ _ : FreeE w, k) • Measure.pi (fun _ : FreeE w => (volume : Measure ℂ)) := pi_smul _ _
  set K1 := ∏ _ : FreeE w, k with hK1
  have hK1t : K1 ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => hkt
  have hK10 : K1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hk0
  haveI : SigmaFinite (K1 • Measure.pi (fun _ : FreeE w => (volume : Measure ℂ))) := sf_smul _ hK1t
  refine ⟨∏ _ : InfinitePlace X.B.I.F, K1, Finset.prod_ne_zero_iff.2 fun _ _ => hK10,
    ENNReal.prod_ne_top fun _ _ => hK1t, ?_⟩
  unfold muStab
  rw [← hk]
  simp_rw [hin]
  exact pi_smul _ _
end Formalism.L2.SG.NGPin
