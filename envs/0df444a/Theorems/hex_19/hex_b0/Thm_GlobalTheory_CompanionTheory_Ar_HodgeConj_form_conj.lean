-- Prove2me | Theorems.hex_19.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_form_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.form_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:23:54.667907+00:00
-- url     : https://prove2.me/theorems/19b0aa1b-6bb8-53fb-a1d8-80ab1f1f100e
-- title:
--   Hodge Conj: form conj
-- statement:
--   The Hodge Conj construction uses the form conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L178-L181

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.form_conj (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    a ⬝ᵥ (Hm.map (starRingEnd ℂ)).mulVec (star b) =
      starRingEnd ℂ (star a ⬝ᵥ Hm.mulVec (star (star b))) := by sorry
