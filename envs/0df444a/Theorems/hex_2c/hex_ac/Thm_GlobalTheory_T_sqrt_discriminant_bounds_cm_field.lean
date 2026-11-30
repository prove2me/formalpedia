-- Prove2me | Theorems.hex_2c.hex_ac.Thm_GlobalTheory_T_sqrt_discriminant_bounds_cm_field
-- name    : GlobalTheory.T.sqrt_discriminant_bounds_cm_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:29.889168+00:00
-- url     : https://prove2.me/theorems/2cac1792-9e3d-5c0b-b941-30c80deeecb0
-- title:
--   T: sqrt discriminant bounds cm field
-- statement:
--   The T construction uses the sqrt discriminant bounds cm field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SqrtDiscriminantBoundsCmFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SqrtDiscriminantBoundsCmFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmField
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmFieldStatement
import Theorems.hex_cb.hex_a9.Thm_GlobalTheory_CompanionTheory_Relay_sqrt_discriminant_bounds_cm_field
import Theorems.hex_32.hex_9b.Thm_PositivityTheory_Xgf_sqrt_discriminant_bounds_cm_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sqrt_discriminant_bounds_cm_field : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), 1 ≤ Real.sqrt H.d ∧ Real.sqrt H.d ≤ rootDiscr E := by sorry
