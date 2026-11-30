-- Prove2me | Theorems.hex_14.hex_92.Thm_GlobalTheory_SlopeStep_gram_last_bound
-- name    : GlobalTheory.SlopeStep.gram_last_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:15.98901+00:00
-- url     : https://prove2.me/theorems/14925b36-aa90-4daa-bd8c-8a269c42e5e7
-- title:
--   Slope Step: gram last bound
-- statement:
--   The Slope Step construction uses the gram last bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLemmaSmallVector.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLemmaSmallVector.lean#L9-L58

import Mathlib
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_a1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SlopeStep

theorem GlobalTheory.SlopeStep.gram_last_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (v : Fin (n + 1) → V)
    (hli : LinearIndependent K v) (φ : Fin (n + 1) → ℂ) (hφ : ∀ a : Fin n, φ a.castSucc = 0)
    (B : ℝ)
    (hB : ∀ c : Fin (n + 1) → ℂ, ‖∑ a, c a * φ a‖ ^ 2 ≤
      B ^ 2 * (∑ a, ∑ b, starRingEnd ℂ (c a) * c b * h.form σ (v a) (v b)).re) :
    ‖φ (Fin.last n)‖ ^ 2 * (h.gram σ (fun a : Fin n => v a.castSucc)).det.re ≤
      B ^ 2 * (h.gram σ v).det.re := by sorry
