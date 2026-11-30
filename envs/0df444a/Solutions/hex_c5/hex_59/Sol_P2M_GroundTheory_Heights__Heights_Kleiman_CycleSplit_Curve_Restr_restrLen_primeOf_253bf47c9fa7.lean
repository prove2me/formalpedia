-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:08.267168+00:00
-- url     : https://prove2.me/submissions/464f4653-b8bb-4594-9d8d-f38b26551b54

import Mathlib
import Definitions.hex_ae.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_70.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitCurveRestr
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve.Restr
variable {S : Type u} [CommRing S] {K' : Type w} [Field K'] [Algebra S K'] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve.Restr
theorem _root_.solution (y : Fin (N + 1) → K') {j : Fin (N + 1)} (hyj : y j ≠ 0)
    (F : SubSystem S y K') :
    restrLen (primeOf (S := S) y) F = ((Module.length S F.secs).toNat : ℤ) := by
  have hid : ∀ I : Chart y, idealMod (x := y) (primeOf (S := S) y) I = ⊥ := by
    intro I
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨f, s, e, hf, _, hfe, _, rfl⟩
    rw [(mem_primeOf_of_isHomogeneous y hfe).mp hf, zero_div]
  have hbot : ∀ I : Chart y, (F.twist (idealSys y (primeOf (S := S) y))).sub I = ⊥ := by
    intro I
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨q, hq, z, _, rfl⟩
    have hq' : q ∈ idealMod (x := y) (primeOf (S := S) y) I := hq
    rw [hid I, Submodule.mem_bot] at hq'
    rw [hq', zero_smul]
  have hsecs : (F.twist (idealSys y (primeOf (S := S) y))).secs = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    have h1 := (Submodule.mem_iInf _).mp hz (singleChart hyj)
    rw [Submodule.restrictScalars_mem, hbot] at h1
    exact h1
  unfold restrLen
  rw [hsecs, Submodule.comap_bot, Submodule.ker_subtype,
    (Submodule.quotEquivOfEqBot (⊥ : Submodule S F.secs) rfl).length_eq]
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve.Restr
