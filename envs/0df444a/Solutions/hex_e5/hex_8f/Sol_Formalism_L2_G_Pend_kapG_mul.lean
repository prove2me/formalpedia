-- Prove2me | solution 1 for Formalism.L2.G.Pend.kapG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:41.896476+00:00
-- url     : https://prove2.me/submissions/b69e78d0-6a6d-4bf1-8ff2-929b0f1a62e2

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_5f.hex_8c.Thm_Formalism_L2_G_Pend_gamAt_mul
import Theorems.hex_74.hex_63.Thm_Formalism_L2_G_Pend_cA_mul
import Theorems.hex_c5.hex_a5.Thm_Formalism_L2_G_Pend_pPart_mul
import Theorems.hex_56.hex_6c.Thm_Formalism_L2_G_Pend_kapG_eq
import Theorems.hex_52.hex_d2.Thm_Formalism_L2_G_Pend_chiC_mul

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
theorem _root_.solution (j : ℕ) (c : X.Lv.comp j) (γ γ' : (X.Lv.lev j c).Γ) :
    kapG X Kc j c (γ * γ') = kapG X Kc j c γ * kapG X Kc j c γ' := by
  rw [kapG_eq, kapG_eq, kapG_eq, gamAt_mul, cA_mul, pPart_mul X hp0, chiC_mul]
  ring
end Formalism.L2.G.Pend
