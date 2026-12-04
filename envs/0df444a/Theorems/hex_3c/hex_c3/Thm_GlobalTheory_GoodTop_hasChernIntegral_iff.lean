-- Prove2me | Theorems.hex_3c.hex_c3.Thm_GlobalTheory_GoodTop_hasChernIntegral_iff
-- name    : GlobalTheory.GoodTop.hasChernIntegral_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:36:26.900314+00:00
-- url     : https://prove2.me/theorems/3cc3dcec-4368-534e-a512-39ed9a71143d
-- title:
--   Good Top: has Chern Integral iff
-- statement:
--   The Good Top construction uses the has Chern Integral iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EndValuedForm11Coeffs.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EndValuedForm11Coeffs.lean#L86-L89

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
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
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.ChartGlue GlobalTheory.HermFrame GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.GoodTop
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle
variable {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ} {m : ℕ}

theorem GlobalTheory.GoodTop.hasChernIntegral_iff (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens)
    (H : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ) (t : ℝ) :
    HasChernIntegral E O H (MvPolynomial.X ((), X.dim)) t ↔
      HasInt (fun c : AlgChart X.str σ X.dim => c.e) (topDens E H) (ptsIn X.str σ O) t := by sorry
