-- Prove2me | Theorems.hex_0a.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_det_gram
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:11:22.427109+00:00
-- url     : https://prove2.me/theorems/0a811385-b164-4938-a677-e92397cd8134
-- title:
--   Self Dual Covol: det gram
-- statement:
--   The Self Dual Covol construction uses the det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L61-L104

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_gram {g : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (Fin g → ℂ))
    (he : ∀ z w : Fin g → ℂ, (z ⬝ᵥ star w).re = ∑ a, e.repr z a * e.repr w a)
    (Hm : Matrix (Fin g) (Fin g) ℂ) (v : ι → Fin g → ℂ) :
    (Matrix.of fun i j => (v i ⬝ᵥ Hm.mulVec (star (v j))).im).det =
      (e.det v) ^ 2 * Complex.normSq Hm.det := by sorry
