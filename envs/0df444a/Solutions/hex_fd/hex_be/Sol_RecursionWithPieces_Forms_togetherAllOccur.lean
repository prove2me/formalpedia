-- Prove2me | solution 1 for RecursionWithPieces.Forms.togetherAllOccur
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T13:11:32.575049+00:00
-- url     : https://prove2.me/submissions/d20ab606-e182-4f76-a3cd-2d660e809642

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_44.hex_f6.Def_RecursionWithPieces_Main
import Definitions.hex_13.hex_b3.Def_VariableBound_Paper_Forms
import Definitions.hex_e3.hex_d1.Def_VariableBound_Paper_Decide
import Definitions.hex_ef.hex_4a.Def_VariableBound_Paper_MainTheorem
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_7c.hex_56.Def_RecursionWithPieces_Forms
import Theorems.hex_dc.hex_4a.Thm_SatM_targetUniform_all
import Theorems.hex_1b.hex_5d.Thm_VariableBound_Paper_together_of


set_option autoImplicit false
section
section
open RecursionWithPieces RecursionWithPieces.Forms
open MainTheoremForms VariableBound.Paper RecursionWithPieces
namespace RecursionWithPieces.Forms
theorem _root_.solution : TogetherAllOccur := together_of SatM.targetUniform_all
end RecursionWithPieces.Forms
