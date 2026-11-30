-- Prove2me | solution 1 for ClauseBound.Boson.HalfSum.coe_lst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:19:06.323901+00:00
-- url     : https://prove2.me/submissions/b25858a4-af18-4727-936d-dd6bf864fd1a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
import Definitions.hex_c2.hex_dd.Def_ClauseBound_Boson_Defs2
import Definitions.hex_6a.hex_79.Def_ClauseBound_Boson_WickPlus
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Definitions.hex_44.hex_08.Def_ClauseBound_Boson_Defs
import Definitions.hex_cb.hex_b2.Def_ClauseBound_Boson_HalfSum

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Boson ClauseBound.Boson.HalfSum
open Finset
namespace ClauseBound.Boson.HalfSum
theorem _root_.solution {h : ℕ} (q : Nat.Partition h) : ((lst q : List ℕ) : Multiset ℕ) = q.parts := Multiset.coe_toList _
end ClauseBound.Boson.HalfSum
