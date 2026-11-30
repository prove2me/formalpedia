-- Prove2me | Theorems.hex_16.hex_b8.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_support_degree
-- name    : Formalism.MainNotions.LemmaBAlt.column_kernel_support_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:42:35.73898+00:00
-- url     : https://prove2.me/theorems/16b86dd7-4877-400d-80bb-6366253d5986
-- title:
--   Lemma BAlt: column kernel support degree
-- statement:
--   The Lemma BAlt construction uses the column kernel support degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L704-L771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L704-L771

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
variable {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.column_kernel_support_degree (R : Type*) [CommRing R] {N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (Pa : PPath n N LL B)
    (c : ℤ) (j : ℕ) (hj : j < N + 1) : SupportDegree (columnDegree (Pa.mu ⟨j, hj⟩) c) (Kcol R Pa.mu c j) := by sorry
