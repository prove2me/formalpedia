-- Prove2me | solution 1 for PES.toLTSI_LPV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:20:04.248216+00:00
-- url     : https://prove2.me/submissions/6eb12c7d-cc99-4011-b192-49e6ed500ce2

import Definitions.hex_00.hex_ec.Def_EventStructures_Prime_Basic
import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_0b.hex_f9.Def_EventStructures_Stable_LTSI
import Definitions.hex_de.hex_17.Def_EventStructures_Family_LTSI
import Definitions.hex_6c.hex_be.Def_EventStructures_Prime_LTSI
import Theorems.hex_f7.hex_83.Thm_PES_toLTSI_eq
import Theorems.hex_ae.hex_69.Thm_ConfFamily_toLTSI_LPV


set_option autoImplicit true
variable {L : Type*}
open PES
variable (es : PES L)
open Configuration
local infix:50 " ⊢ " => enables es
local infixl:50 " ⋈ " => es.concurrent
namespace PES
theorem _root_.solution : LTSI.LPV (toLTSI es) :=
  toLTSI_eq es ▸ ConfFamily.toLTSI_LPV es.toFamily
end PES
