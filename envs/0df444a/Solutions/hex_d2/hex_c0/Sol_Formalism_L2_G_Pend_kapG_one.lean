-- Prove2me | solution 1 for Formalism.L2.G.Pend.kapG_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:10:56.237943+00:00
-- url     : https://prove2.me/submissions/c9ddbe74-7639-418d-8e9a-63fb4a3bbcfc

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_e5.hex_8f.Thm_Formalism_L2_G_Pend_kapG_mul
import Theorems.hex_15.hex_1f.Thm_Formalism_L2_G_Pend_kapG_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hp0 : (p : Kc) ≠ 0)
include hp0
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) : kapG X Kc j c 1 = 1 := by
  have h := kapG_mul X Kc hp0 j c 1 1
  rw [mul_one] at h
  exact (mul_eq_left₀ (kapG_ne_zero X Kc hp0 j c 1)).1 h.symm
end Formalism.L2.G.Pend
