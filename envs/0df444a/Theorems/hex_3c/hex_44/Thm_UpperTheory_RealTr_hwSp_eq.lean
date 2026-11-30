-- Prove2me | Theorems.hex_3c.hex_44.Thm_UpperTheory_RealTr_hwSp_eq
-- name    : UpperTheory.RealTr.hwSp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:15:20.0226+00:00
-- url     : https://prove2.me/theorems/3c444aee-d442-59dd-83d2-f42163539aa1
-- title:
--   Real Tr: hw Sp eq
-- statement:
--   The Real Tr construction uses the hw Sp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/ClifMod.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/ClifMod.lean#L107-L108

import Mathlib
import Definitions.hex_0d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RealTrOfAll
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open UpperTheory UpperTheory.RealTr
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel IsWeight KHighest)
variable {n : ℕ}

theorem UpperTheory.RealTr.hwSp_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V) (μ : Wt n) :
    hwSp E1 E2 μ = hw (kF E1 E2) μ := by sorry
