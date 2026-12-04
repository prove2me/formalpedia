-- Prove2me | Theorems.hex_46.hex_29.Thm_GlobalTheory_GalTw_Test_galRul_galRul
-- name    : GlobalTheory.GalTw.Test.galRul_galRul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:04.543945+00:00
-- url     : https://prove2.me/theorems/4629b5a3-cc4c-50e7-9aaa-8e4a01b4ba11
-- title:
--   Test: gal Rul gal Rul
-- statement:
--   The Test construction uses the gal Rul gal Rul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/GalRulGalRul.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/GalRulGalRul.lean#L50-L61

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjugateSectionValuesSemilinear
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_fa.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GalRulGalRul
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.GalTw GlobalTheory.GalTw.Test
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD map_trans evR_spec evR_not evR_map)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.GalTw.Test.galRul_galRul {s t : c.F ≃+* c.F} (hs : Fixes c s) (ht : Fixes c t) {f : Rul Xo c} (hf : Natural c f) :
    galRul ht (galRul hs f) = galRul (fixes_trans hs ht) f := by sorry
