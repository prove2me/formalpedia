-- Prove2me | Theorems.hex_3c.hex_a4.Thm_GlobalTheory_LamF_exists_fractionalIdeal_isLocGen_of_valuation
-- name    : GlobalTheory.LamF.exists_fractionalIdeal_isLocGen_of_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:18.295169+00:00
-- url     : https://prove2.me/theorems/3ca4e628-36d7-5e9f-8848-4e450b55e494
-- title:
--   Lam F: exists fractional Ideal is Loc Gen of valuation
-- statement:
--   The Lam F construction uses the exists fractional Ideal is Loc Gen of valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealLocalGenOfValuation.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFractionalIdealLocalGenOfValuation.lean#L11-L21

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealLocalGenOfValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.LamCM
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LamF

theorem GlobalTheory.LamF.exists_fractionalIdeal_isLocGen_of_valuation : ∀ (K : Type) [Field K] [NumberField K]
    (oa : HeightOneSpectrum (𝓞 K) → ℤ), (Function.support oa).Finite →
    ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 ∧
      ∀ (p : HeightOneSpectrum (𝓞 K)) (a : K), p.valuation K a = WithZero.exp (-oa p) → IsLocGen p a I := by sorry
