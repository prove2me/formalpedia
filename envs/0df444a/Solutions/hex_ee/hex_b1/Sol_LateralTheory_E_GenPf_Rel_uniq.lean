-- Prove2me | solution 1 for LateralTheory.E.GenPf.Rel.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:07.897054+00:00
-- url     : https://prove2.me/submissions/ef4e2112-801e-4b42-8a77-8bd9148fe151

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_e9.hex_d8.Thm_LateralTheory_E_GenPf_locSieve_mem
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
namespace Rel
theorem _root_.solution (hR : RootPow) {q : ℕ} {j k l : ℤ} {X : Scheme.{0}} {y : Sec (tw q k) X}
    {x : Sec (tw q j) X} {z z' : Sec (tw q l) X} (hg : Rel y x z) (hg' : Rel y x z') : z = z' := by
  refine sep _ (locSieve_mem hR l y x x) _ _ ?_
  rintro Y f ⟨t, -, ht, -⟩
  rw [hg f t ht, hg' f t ht]
end Rel
end LateralTheory.E.GenPf
