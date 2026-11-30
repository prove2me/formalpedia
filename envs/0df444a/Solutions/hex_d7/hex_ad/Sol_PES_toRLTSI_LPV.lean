-- Prove2me | solution 1 for PES.toRLTSI_LPV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:20:44.861454+00:00
-- url     : https://prove2.me/submissions/bc1f9fe1-7799-458b-bc5b-99d2c01456bc

import Definitions.hex_00.hex_ec.Def_EventStructures_Prime_Basic
import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_0b.hex_f9.Def_EventStructures_Stable_LTSI
import Definitions.hex_de.hex_17.Def_EventStructures_Family_LTSI
import Definitions.hex_6c.hex_be.Def_EventStructures_Prime_LTSI
import Theorems.hex_0a.hex_fa.Thm_ConfFamily_toRLTSI_LPV
import Theorems.hex_1b.hex_35.Thm_PES_stable
import Theorems.hex_2f.hex_e1.Thm_SES_stable


set_option autoImplicit true
variable {L : Type*}
open PES
variable (es : PES L)
open Configuration
local infix:50 " ⊢ " => enables es
local infixl:50 " ⋈ " => es.concurrent
namespace PES
theorem _root_.solution : RLTSI.LPV (toRLTSI es) :=
  ConfFamily.toRLTSI_LPV es.stable
end PES
