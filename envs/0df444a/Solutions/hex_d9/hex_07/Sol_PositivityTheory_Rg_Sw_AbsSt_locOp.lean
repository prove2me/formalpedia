-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.locOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:23:41.123987+00:00
-- url     : https://prove2.me/submissions/3a57aa49-7356-4d15-a793-c1161939eb2e

import Mathlib
import Definitions.hex_9a.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalCharacterInvCompact
import Definitions.hex_63.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpC
import Theorems.hex_7e.hex_75.Thm_PositivityTheory_Rg_Sw_AbsSt_cz_diff
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_8b.hex_05.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_mR
import Theorems.hex_35.hex_20.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_nbEl
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_mR_ne
import Theorems.hex_86.hex_8c.Thm_PositivityTheory_Rg_Sw_AbsSt_cz_zero
import Theorems.hex_dd.hex_56.Thm_PositivityTheory_Rg_Sw_AbsSt_eigen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw LocOpA
variable {n : ℕ}
set_option maxHeartbeats 800000
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : LV → Iwa → Mult → HolParam → LocOp := by
  intro hLV hIwa hMult hHol n p q e hgood _ _ μ _ _
  let ι : KR n →* M2 n := (Units.coeHom (M2 n)).comp ((GR n).subtype.comp (KR n).subtype)
  have hι : Continuous ι := continuous_mR.comp continuous_subtype_val
  have hιs : ∀ g : M2 n, InK g ↔ ∃ k, ι k = g := by
    intro g
    constructor
    · intro hg
      exact ⟨kOf ⟨g, hg⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.2
  obtain ⟨ψ, a, b, hψ, ha, hb, hne⟩ := hLV n p q hgood (KR n) μ ι hι hιs
  refine ⟨ψ, mkG a ha, mkG b hb, nbEl, czLoc p q e (mkG a ha) (mkG b hb) ψ μ, hψ, fun x => rfl, continuous_nbEl,
    cz_diff hHol p q e _ _ hψ μ, ?_, fun w y => eigen hIwa hMult p q e _ _ ψ μ w y⟩
  rw [cz_zero]
  refine mul_ne_zero (zpow_ne_zero _ (mul_ne_zero (det_mR_ne (mkG a ha)) (det_mR_ne (mkG b hb)))) ?_
  exact hne
end PositivityTheory.Rg.Sw.AbsSt
