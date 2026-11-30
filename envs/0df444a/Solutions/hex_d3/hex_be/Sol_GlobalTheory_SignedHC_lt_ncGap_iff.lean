-- Prove2me | solution 1 for GlobalTheory.SignedHC.lt_ncGap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:56:55.723278+00:00
-- url     : https://prove2.me/submissions/def464ac-ad75-4ec5-ab98-f3f2e7f73a38

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_02.hex_cd.Thm_GlobalTheory_SignedHC_ncGap_eq_coe_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {S : SPar} {h : ℚ} :
    (h : WithTop ℚ) < ncGap S ↔ ∀ x ∈ S, ∀ y ∈ S, x.2 ≠ y.2 → h < |x.1 - y.1| := by
  constructor
  · intro H x hx y hy hs
    have := H.trans_le (min_le (mem_ncDists.2 ⟨x, hx, y, hy, hs, rfl⟩))
    exact_mod_cast this
  · intro H
    cases hg : ncGap S with
    | top => exact WithTop.coe_lt_top _
    | coe g =>
      obtain ⟨⟨x, hx, y, hy, hs, rfl⟩, -⟩ := ncGap_eq_coe_iff.1 hg
      exact_mod_cast H x hx y hy hs
end GlobalTheory.SignedHC
