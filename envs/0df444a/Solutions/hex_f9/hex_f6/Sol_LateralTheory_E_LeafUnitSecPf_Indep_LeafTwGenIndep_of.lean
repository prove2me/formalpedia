-- Prove2me | solution 1 for LateralTheory.E.LeafUnitSecPf.Indep.LeafTwGenIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:45.337629+00:00
-- url     : https://prove2.me/submissions/98a5f2b6-dace-40ac-be59-efab24ea7575

import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Theorems.hex_02.hex_ef.Thm_LateralTheory_E_LeafUnitSecPf_Indep_twGen_pow
import Theorems.hex_03.hex_86.Thm_LateralTheory_E_LeafOneSpecPf_sec_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf LateralTheory.E.LeafUnitSecPf.Indep
namespace LateralTheory.E.LeafUnitSecPf.Indep
theorem _root_.solution (hL : LeafPowLocal) : LeafTwGenIndep := by
  intro q _ U ζ ξ
  obtain ⟨S, hS, hSa⟩ := hL q U ζ ξ
  refine LateralTheory.E.LeafOneSpecPf.sec_sep (ZMod q) (tw q 0) U S hS _ _ fun V g hg => ?_
  obtain ⟨a, ha⟩ := hSa V g hg
  rw [twGen_res, twGen_res]
  exact (twGen_pow _ _ a ha).symm
end LateralTheory.E.LeafUnitSecPf.Indep
