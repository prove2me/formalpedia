-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsC_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:29:40.087674+00:00
-- url     : https://prove2.me/submissions/bc547105-9381-49e3-950f-933b8e443b1d

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_28.hex_59.Thm_Formalism_MainNotions_Inhab_bsC_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {N N' : ℕ} [NeZero N] [NeZero N'] (hN : N = N') (h t : ZMod N) (h' t' : ZMod N')
    (hh : h.val = h'.val) (ht : t.val = t'.val) : (bsC h t).val = (bsC h' t').val := by
  rw [bsC_val, bsC_val, hh, ht, hN]
end Formalism.MainNotions.Inhab
