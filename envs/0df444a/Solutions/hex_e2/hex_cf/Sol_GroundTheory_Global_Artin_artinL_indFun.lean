-- Prove2me | solution 1 for GroundTheory.Global.Artin.artinL_indFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:36:38.93656+00:00
-- url     : https://prove2.me/submissions/7507c9fd-6a55-4ba7-8fcb-9956fb43c64a

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Theorems.hex_79.hex_8c.Thm_GroundTheory_Global_Artin_artinLogL_indFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
namespace GroundTheory.Global.Artin
theorem _root_.solution [Fintype Gal(L/K)] [Fintype H] {f : H → ℂ} (hf : IsClassFun f) {s : ℂ}
    (hs : 1 < s.re) :
    artinL K L (indFun H.subtype f) s = artinL (fixedField H) L (fixedFieldFun H f) s := by
  rw [artinL, artinL, artinLogL_indFun H hf hs]
end GroundTheory.Global.Artin
