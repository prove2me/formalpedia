-- Prove2me | Theorems.hex_04.hex_5c.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_in_filtration_zero
-- name    : Formalism.MainNotions.LemmaBAlt.column_kernel_in_filtration_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:25.820042+00:00
-- url     : https://prove2.me/theorems/045ced78-a997-530c-a3d7-74f0b76efe65
-- title:
--   Lemma BAlt: column kernel in filtration zero
-- statement:
--   The Lemma BAlt construction uses the column kernel in filtration zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L918-L931
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L918-L931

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

theorem Formalism.MainNotions.LemmaBAlt.column_kernel_in_filtration_zero (e : ℤ) (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) :
    ComponentsInFiltration (laurentDegreeFiltration N n e) 0 (Kcol (GLLaurent ℤ n) mu c j) := by sorry
