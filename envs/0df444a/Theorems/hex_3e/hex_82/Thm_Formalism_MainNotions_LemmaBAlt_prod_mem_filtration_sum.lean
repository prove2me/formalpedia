-- Prove2me | Theorems.hex_3e.hex_82.Thm_Formalism_MainNotions_LemmaBAlt_prod_mem_filtration_sum
-- name    : Formalism.MainNotions.LemmaBAlt.prod_mem_filtration_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:37.843886+00:00
-- url     : https://prove2.me/theorems/3e820da8-85d8-514b-9340-f1c44caa5f9e
-- title:
--   Lemma BAlt: prod mem filtration sum
-- statement:
--   The Lemma BAlt construction uses the prod mem filtration sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1029-L1035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1029-L1035

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.prod_mem_filtration_sum {Q : Type*} [CommRing Q] (Fl : flt_Fil Q) (s : Finset ℤ) (f : ℤ → Q) (τ : ℤ → ℤ)
    (h : ∀ c ∈ s, f c ∈ Fl.F (τ c)) : ∏ c ∈ s, f c ∈ Fl.F (∑ c ∈ s, τ c) := by sorry
