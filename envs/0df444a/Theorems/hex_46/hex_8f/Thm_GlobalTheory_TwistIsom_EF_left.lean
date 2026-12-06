-- Prove2me | Theorems.hex_46.hex_8f.Thm_GlobalTheory_TwistIsom_EF_left
-- name    : GlobalTheory.TwistIsom.EF_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:27.077084+00:00
-- url     : https://prove2.me/theorems/468fcd31-4fe1-514e-ab8a-548dbe6f6fd1
-- title:
--   Twist Isom: EF left
-- statement:
--   The Twist Isom construction uses the EF left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean#L57-L59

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

theorem GlobalTheory.TwistIsom.EF_left {n : ℕ} {x : D.La} (hx : D.ModN n x) (y : D.La) : (n : ℤ) ∣ D.EF x y := by sorry
