-- Prove2me | Theorems.hex_47.hex_39.Thm_GlobalTheory_UPoincTop_uStB
-- name    : GlobalTheory.UPoincTop.uStB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T11:50:41.361064+00:00
-- url     : https://prove2.me/theorems/473906d2-ee1c-5474-af87-315663478a47
-- title:
--   UPoinc Top: u St B
-- statement:
--   The UPoinc Top construction uses the u St B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToroidalSeparationOfBase.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToroidalSeparationOfBase.lean#L90-L90

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleTwistNormalisedBlowupNoetherianDomain
import Definitions.hex_a1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationsExistStatement
import Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationExistsBoundaryIdealStatement
import Definitions.hex_ee.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparationNormalizedBlowupUnitaryCompactificatioStatement
import Definitions.hex_a8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreNormalProjectiveAmpleCharZeroStatement
import Definitions.hex_04.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormBl
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIntersectionNumberNonnegSubscheme
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoincTop

theorem GlobalTheory.UPoincTop.uStB : GlobalTheory.UChart.UStB := by sorry
