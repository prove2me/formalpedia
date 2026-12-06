-- Prove2me | Theorems.hex_3d.hex_b4.Thm_GlobalTheory_TwistIsom_EF_congr
-- name    : GlobalTheory.TwistIsom.EF_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:26.082311+00:00
-- url     : https://prove2.me/theorems/3db469c8-83d7-5f67-8eca-e5a25f9701d5
-- title:
--   Twist Isom: EF congr
-- statement:
--   The Twist Isom construction uses the EF congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L65-L69

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.TwistIsom
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} (D : Datum H)

theorem GlobalTheory.TwistIsom.EF_congr {n : ℕ} {x x' y y' : D.La} (hx : D.ModN n (x' - x)) (hy : D.ModN n (y' - y)) :
    (n : ℤ) ∣ D.EF x' y' - D.EF x y := by sorry
