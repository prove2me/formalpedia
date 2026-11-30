-- Prove2me | solution 1 for Groundwork.size_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:19:58.532901+00:00
-- url     : https://prove2.me/submissions/9909b86f-9522-4a28-a3be-47ca0eb502df

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c0.hex_5c.Def_StepMachineStatements
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped

set_option autoImplicit false
section
open Groundwork
variable {α β : Type}
namespace Groundwork
theorem _root_.solution [HasSize α] : size (none : Option α) = 1 := rfl
end Groundwork
