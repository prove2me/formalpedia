-- Prove2me | solution 1 for LateralTheory.E.LeafUnitSecPf.LeafUnitSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:50:25.933701+00:00
-- url     : https://prove2.me/submissions/4aa8f2d6-0798-4a80-bbb1-c7ad966c17d6

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Theorems.hex_43.hex_48.Thm_LateralTheory_E_LeafUnitSecPf_res_comp
import Theorems.hex_10.hex_91.Thm_LateralTheory_E_LeafUnitSecPf_res_id
import Theorems.hex_bf.hex_d1.Thm_LateralTheory_E_LeafUnitSecPf_one_char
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf
namespace LateralTheory.E.LeafUnitSecPf
theorem _root_.solution (hP : LateralTheory.E.LeafOneSpecPf.LeafPrimCover) (hI : LeafTwGenIndep) :
    LateralTheory.E.LeafOneExistsPf.LeafUnitSec := by
  intro q _
  refine ⟨one hP hI q, fun V U g hU hV => ?_, fun U hU ζ => ?_⟩
  · refine LateralTheory.E.LeafOneSpecPf.sec_sep (ZMod q) (tw q 0) V (cov hP q V hV) (cov_mem hP q V hV) _ _ fun W h hh => ?_
    obtain ⟨ζ⟩ := cov_prim hP q V hV W h hh
    rw [res_comp, one_char hP hI q U hU W _ ζ, one_char hP hI q V hV W h ζ]
  · rw [← one_char hP hI q U hU U (𝟙 U) ζ, res_id]
end LateralTheory.E.LeafUnitSecPf
