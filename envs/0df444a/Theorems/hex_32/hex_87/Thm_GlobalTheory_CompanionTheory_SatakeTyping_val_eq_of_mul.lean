-- Prove2me | Theorems.hex_32.hex_87.Thm_GlobalTheory_CompanionTheory_SatakeTyping_val_eq_of_mul
-- name    : GlobalTheory.CompanionTheory.SatakeTyping.val_eq_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:55.743942+00:00
-- url     : https://prove2.me/theorems/3287c7bf-1c40-5333-b299-5a6821f0e493
-- title:
--   Satake Typing: val eq of mul
-- statement:
--   The Satake Typing construction uses the val eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L144-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L144-L160

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CompanionTheory.SatakeTyping.val_eq_of_mul {a c : WithZero (Multiplicative ℤ)} (ha : a < 1) (hc : c ≤ 1)
    (h : a * c = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    a = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by sorry
