-- Prove2me | Theorems.hex_25.hex_2c.Thm_Formalism_HN_ex_rk
-- name    : Formalism.HN.ex_rk
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:28:14.970334+00:00
-- url     : https://prove2.me/theorems/252c69c9-59de-47c1-9a52-f68cf0004dcd
-- title:
--   HN: ex rk
-- statement:
--   The HN construction uses the ex rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean#L136-L137

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_54.hex_10.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Example
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.HN
open PolygonExample
local notation "ρx" => AddMonoidHom.id E2

theorem Formalism.HN.ex_rk (N : Submodule ℤ E2) : rk ρx N = Formalism.F.rk N := by sorry
