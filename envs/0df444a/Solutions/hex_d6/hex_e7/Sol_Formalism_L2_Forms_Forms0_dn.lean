-- Prove2me | solution 1 for Formalism.L2.Forms.Forms0.dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:06.280758+00:00
-- url     : https://prove2.me/submissions/8561c3da-7e61-4d9e-ba57-ca4f372c33f9

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Forms_DnNatTie_dnTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
namespace Formalism.L2.Forms
namespace Forms0
theorem _root_.solution {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (i : ℕ) (hi : i ≤ D.R.m) (h : i = 0) :
    DnTie (T.lv i hi h) (T.cls i hi h) (T.val i hi h) := by
  subst h
  show DnTie T.lv0 T.cls0 T.val0
  exact DnNatTie.dnTie T.down_natural_level_zero
end Forms0
end Formalism.L2.Forms
