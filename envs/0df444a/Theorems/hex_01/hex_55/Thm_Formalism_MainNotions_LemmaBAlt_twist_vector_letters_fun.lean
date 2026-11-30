-- Prove2me | Theorems.hex_01.hex_55.Thm_Formalism_MainNotions_LemmaBAlt_twist_vector_letters_fun
-- name    : Formalism.MainNotions.LemmaBAlt.twist_vector_letters_fun
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:37.881047+00:00
-- url     : https://prove2.me/theorems/0155cd1b-9efe-5160-b516-33d557a7509e
-- title:
--   Lemma BAlt: twist vector letters fun
-- statement:
--   The Lemma BAlt construction uses the twist vector letters fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L588-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L588-L594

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
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.twist_vector_letters_fun {l : Fin N} (hl : l ∈ S) (hv : LL.vec l = true) :
    (fun m => twistSub (R := ℤ) LL S jj (letVec (n := n) ℤ l m)) =
      fun m => letVec (GLLaurent ℤ n) l m + (laurentPower N n 1 - 1) * twistRowVector N jj m *
        ∑ b, twistColumnVector N jj b * letVec (GLLaurent ℤ n) l b := by sorry
