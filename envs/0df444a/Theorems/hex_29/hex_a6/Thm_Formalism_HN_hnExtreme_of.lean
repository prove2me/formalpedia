-- Prove2me | Theorems.hex_29.hex_a6.Thm_Formalism_HN_hnExtreme_of
-- name    : Formalism.HN.hnExtreme_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:30:34.362015+00:00
-- url     : https://prove2.me/theorems/29a6f373-9354-4ee1-8714-7eca047fccf5
-- title:
--   HN: hn Extreme of
-- statement:
--   The HN construction uses the hn Extreme of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/HNExtreme.lean#L25-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/HNExtreme.lean#L25-L112

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Definitions.hex_3f.hex_3c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNStep
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_65.hex_16.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RatioMax
import Definitions.hex_b4.hex_4c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FinSup
import Definitions.hex_af.hex_15.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ExistsSmulMemOfFinrankEq
import Definitions.hex_b1.hex_5f.Def_Lemmata_GeneralBFactLeftForm_Imports
import Definitions.hex_1c.hex_38.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNExtreme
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
universe u v w

theorem Formalism.HN.hnExtreme_of (h1 : HNSlopes.{u, v, w}) (h2 : MuChar.{u, v, w}) (h3 : HNStep.{u, v, w})
    (h4 : SatBasic.{u, v, w}) : HNExtreme.{u, v, w} := by sorry
