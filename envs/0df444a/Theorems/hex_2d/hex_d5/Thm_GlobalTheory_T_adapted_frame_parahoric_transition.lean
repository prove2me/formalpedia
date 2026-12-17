-- Prove2me | Theorems.hex_2d.hex_d5.Thm_GlobalTheory_T_adapted_frame_parahoric_transition
-- name    : GlobalTheory.T.adapted_frame_parahoric_transition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:30:51.251709+00:00
-- url     : https://prove2.me/theorems/2dd58f04-b24d-54bf-8aab-db88548d6ad1
-- title:
--   T: adapted frame parahoric transition
-- statement:
--   The T construction uses the adapted frame parahoric transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransitionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransitionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransition
import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_8a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransitionStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_frame_parahoric_transition : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ (y : Y.X) (A : Mat r Y.Fn), AdFrame e fl y A → Par 0 ((ratOf Y).O y).toSubring A ∧ ∀ A' : Mat r Y.Fn, AdFrame e fl y A' → Par r ((ratOf Y).O y).toSubring (A' * A⁻¹) := by sorry
