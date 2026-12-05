-- Prove2me | Theorems.hex_03.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_GE_Step_gr__grT_5dfc0ea15f19
-- name    : P2M_GlobalTheory_CompanionTheory_GE_Step_gr__grT_5dfc0ea15f19
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:55:49.184249+00:00
-- url     : https://prove2.me/theorems/03048e4f-1503-5ec2-b7d0-11c4799efb82
-- title:
--   P2 M Global Theory Companion Theory GE Step gr  gr T 5dfc0ea15f19: P2 M Global Theory Companion Theory GE Step gr  gr T 5dfc0ea15f19
-- statement:
--   The P2 M Global Theory Companion Theory GE Step gr  gr T 5dfc0ea15f19 construction uses the P2 M Global Theory Companion Theory GE Step gr  gr T 5dfc0ea15f19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L72-L75

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}

theorem P2M_GlobalTheory_CompanionTheory_GE_Step_gr__grT_5dfc0ea15f19 {S : ℕ → Subobject P} (hS : ∀ e, S (e + 1) ≤ S e) {r : Γ(X, ⊤)}
    (hr : MapsDown S r) (e : ℕ) :
    grπ hS e ≫ grT hS hr e = mulLvl hr e ≫ grπ hS (e + 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«Step».«grπ_grT» := P2M_GlobalTheory_CompanionTheory_GE_Step_gr__grT_5dfc0ea15f19
