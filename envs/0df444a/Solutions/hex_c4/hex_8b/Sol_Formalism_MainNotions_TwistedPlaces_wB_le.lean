-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.wB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:29.569025+00:00
-- url     : https://prove2.me/submissions/43b8106a-c127-48f2-baba-4ce77e994468

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_23.hex_64.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
import Theorems.hex_7e.hex_ab.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
import Theorems.hex_ee.hex_30.Thm_P2M_Formalism_MainNotions_TwistedPlaces_bT_le_two_mul_b__9b5640bdd37d
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) : wB L ≤ 3 * L.sc.b' + L.etaSz := by
  unfold wB
  have hw := w''_le_b' L
  have hb' := b'_ge_one L
  have hx := L.sc.one_lt_alt
  have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self (b'_pos L).le hx.le
  apply max_le
  · linarith
  · have : (⨆ t : D.host.TT, (L.bT t : ℝ)) ≤ 2 * L.sc.b' :=
      Real.iSup_le (fun t => bT_le_two_mul_b' L P t) (by linarith)
    linarith
end Formalism.MainNotions.TwistedPlaces
