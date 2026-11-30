-- Prove2me | Theorems.hex_2a.hex_f4.Thm_UpperTheory_RealTr_chRF
-- name    : UpperTheory.RealTr.chRF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:26.526413+00:00
-- url     : https://prove2.me/theorems/2af4a4de-0f68-5252-bd20-2c94fbc944eb
-- title:
--   Real Tr: ch RF
-- statement:
--   The Real Tr construction uses the ch RF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/SymOfMul.lean#L230-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/SymOfMul.lean#L230-L247

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_07.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgSmul
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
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
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)

theorem UpperTheory.RealTr.chRF :
    ∀ n : ℕ, alt ((2 : ℝ) • rhoV n) = alt (rhoV n) * chR n ∧ alt (rhoV n) ≠ 0 ∧ chR n ≠ 0 ∧ Sym (chR n) ∧ (∀ x, cf (chR n) (-x) = cf (chR n) x) ∧
      (∀ x, cf (chR n) x ≠ 0 → ∃ B ⊆ posP n, x = rhoV n - wtB B) ∧
      ∏ a, ∏ b, (1 + ex (rt a b)) = (2 : ℂ) ^ n • (chR n * chR n) ∧ wtB (posP n) = (2 : ℝ) • rhoV n ∧
      ∀ B : Finset (Fin n × Fin n), wtB B = ∑ p ∈ B, rt p.1 p.2 := by sorry
