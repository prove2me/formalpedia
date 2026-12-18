-- Prove2me | Theorems.hex_02.hex_fe.Thm_GlobalTheory_PoincTop_poinSt
-- name    : GlobalTheory.PoincTop.poinSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:19.327745+00:00
-- url     : https://prove2.me/theorems/02fefbfa-3924-5fe2-8c62-7a592ab7eb0d
-- title:
--   Poinc Top: poin St
-- statement:
--   The Poinc Top construction uses the poin St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedBlowupAmpleDivisorCompactification.lean#L18-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedBlowupAmpleDivisorCompactification.lean#L18-L54

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactificationStatement
import Definitions.hex_f1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedBlowupCyclotomicAwayProjectiveStatement
import Definitions.hex_68.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleTwistNormalisedBlowupNoetherianDomainStatement
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedBlowupAmpleDivisorCompactification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.PoincTop

theorem GlobalTheory.PoincTop.poinSt : PoinSt := by sorry
