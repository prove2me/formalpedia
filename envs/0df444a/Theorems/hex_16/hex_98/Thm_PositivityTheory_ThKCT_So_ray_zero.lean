-- Prove2me | Theorems.hex_16.hex_98.Thm_PositivityTheory_ThKCT_So_ray_zero
-- name    : PositivityTheory.ThKCT.So.ray_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:12.031049+00:00
-- url     : https://prove2.me/theorems/16986662-2436-56bf-a24f-fe058d6214e8
-- title:
--   So: ray zero
-- statement:
--   The So construction uses the ray zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L91-L104

import Mathlib
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open PositivityTheory.ThKOwn.KPol
open scoped SchwartzMap LineDeriv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (lam : V →ₗ[ℝ] V →L[ℝ] ℝ)

theorem PositivityTheory.ThKCT.So.ray_zero (f : 𝓢(V, ℂ)) (x : V) (c : ℂ) (h : ∀ t : ℝ, fderiv ℝ f (t • x) x = t * c * f (t • x)) (h0 : f 0 = 0) : f x = 0 := by sorry
