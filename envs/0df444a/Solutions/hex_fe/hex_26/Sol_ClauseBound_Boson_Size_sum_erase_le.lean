-- Prove2me | solution 1 for ClauseBound.Boson.Size.sum_erase_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:49:07.30812+00:00
-- url     : https://prove2.me/submissions/839a951e-7f28-4934-ab34-ecb806652649

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c2.hex_dd.Def_ClauseBound_Boson_Defs2
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_ae.hex_87.Def_ClauseBound_Rec_Window
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Boson
open Finset
open ClauseBound.Boson.Size
namespace ClauseBound.Boson.Size
theorem _root_.solution (π : Multiset ℕ) (l : ℕ) : (π.erase l).sum ≤ π.sum := by
  by_cases h : l ∈ π
  · rw [← Multiset.sum_erase h]
    exact Nat.le_add_left _ _
  · rw [Multiset.erase_of_notMem h]
end ClauseBound.Boson.Size
