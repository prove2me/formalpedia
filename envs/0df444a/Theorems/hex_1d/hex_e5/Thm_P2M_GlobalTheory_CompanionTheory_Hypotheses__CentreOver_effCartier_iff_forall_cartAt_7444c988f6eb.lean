-- Prove2me | Theorems.hex_1d.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_effCartier_iff_forall_cartAt_7444c988f6eb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_effCartier_iff_forall_cartAt_7444c988f6eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:03:18.519489+00:00
-- url     : https://prove2.me/theorems/1de5e060-a4dc-4844-87af-67c6b294aa8f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Centre Over eff Cartier iff forall cart At 7444c988f6eb: P2 M Global Theory Companion Theory Hypotheses  Centre Over eff Cartier iff forall cart At 7444
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Centre Over eff Cartier iff forall cart At 7444c988f6eb construction uses the P2 M Global Theory Companion Theory Hypotheses  Centre Over eff Cartier iff forall cart At 7444c988f6eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EffCartierIffForallCartAt.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EffCartierIffForallCartAt.lean#L14-L15

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_b3.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EffCartierIffForallCartAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.CentreOver

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_effCartier_iff_forall_cartAt_7444c988f6eb {X : Scheme.{0}} (J : X.IdealSheafData) :
    FinalTheorems.EffCartier J ↔ ∀ x, CartAt J x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«CentreOver».«effCartier_iff_forall_cartAt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_effCartier_iff_forall_cartAt_7444c988f6eb
