-- Prove2me | Theorems.hex_25.hex_10.Thm_GlobalTheory_LowFilt_IsOpp_finrank_int_eq
-- name    : GlobalTheory.LowFilt.IsOpp.finrank_int_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:27:47.152381+00:00
-- url     : https://prove2.me/theorems/2510648f-2304-57df-93dd-702f08e361fa
-- title:
--   Is Opp: finrank int eq
-- statement:
--   The Is Opp construction uses the finrank int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L38-L56

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Theorems.hex_dd.hex_2e.Thm_GlobalTheory_IsLatticeEmb_finrank_int_eq
import Theorems.hex_c3.hex_c6.Thm_GlobalTheory_ToricRank_finrank_int_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
noncomputable section
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.IsOpp.finrank_int_eq {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La} (h : IsOpp D Z Z') :
    Module.finrank ℤ Z' = Module.finrank ℤ Z := by sorry
