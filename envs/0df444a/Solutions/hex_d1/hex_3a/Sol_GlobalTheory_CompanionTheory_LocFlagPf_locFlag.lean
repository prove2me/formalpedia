-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.locFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:21:15.737599+00:00
-- url     : https://prove2.me/submissions/f40f5bfd-7ebf-4efd-832b-9ffae7ab1802

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_f0.hex_e4.Thm_GlobalTheory_CompanionTheory_LocFlagPf_vm_mem
import Theorems.hex_da.hex_71.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_mono
import Theorems.hex_a4.hex_ad.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_perpD
import Theorems.hex_1e.hex_88.Thm_GlobalTheory_CompanionTheory_LocFlagPf_logn_flag
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
namespace GlobalTheory.CompanionTheory.LocFlagPf
theorem _root_.solution : LocFlag := by
  intro E _ _ _ n d W v hI hW hpp
  refine ⟨?_, locSub_mono v hI.2, locSub_perpD v d W, ?_, ?_⟩
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    intro hbot
    have h1 : vm v.embedding w = 0 := by
      have := vm_mem v hw
      rwa [hbot, Submodule.mem_bot] at this
    refine hw0 (funext fun i => ?_)
    exact v.embedding.injective ((congrFun h1 i).trans (map_zero _).symm)
  · rw [locSub_perpD, hpp]
  · intro x y hy W' hW'
    exact logn_flag v W _ W' x y hy hW'
end GlobalTheory.CompanionTheory.LocFlagPf
