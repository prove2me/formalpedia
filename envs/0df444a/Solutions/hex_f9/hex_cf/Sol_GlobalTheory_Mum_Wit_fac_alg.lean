-- Prove2me | solution 1 for GlobalTheory.Mum.Wit.fac_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:01:35.62773+00:00
-- url     : https://prove2.me/submissions/039b37e4-7122-47c8-9059-70f2d92f0495

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
namespace Wit
theorem _root_.solution : Wit.fac.Alg := by
  have hf : Wit.fac.f = 1 := rfl
  have hs : Star.star Wit.fac.e = Wit.fac.e := rfl
  have hi := Wit.fac.idem
  refine ⟨⟨1, one_pos, ?_⟩, ?_, 1, ?_⟩
  · rw [hf, mul_one, one_smul]
  · rw [hf, star_one]
  · rw [hf, hs, mul_one, one_mul, hi]
end Wit
end GlobalTheory.Mum
