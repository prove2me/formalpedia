-- Prove2me | Theorems.hex_40.hex_ac.Thm_Formalism_MainNotions_SumRepresentations_norm_le_one_of_finite
-- name    : Formalism.MainNotions.SumRepresentations.norm_le_one_of_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:01:12.951265+00:00
-- url     : https://prove2.me/theorems/40ac2f47-b91b-5051-a344-2291ff8c6f7f
-- title:
--   Sum Representations: norm le one of finite
-- statement:
--   The Sum Representations construction uses the norm le one of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L343-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L343-L359

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.norm_le_one_of_finite {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] {L : Type} [NormedField L] (ι : O →+* L)
    (hz : ∀ z : ℤ_[l], ‖ι (algebraMap ℤ_[l] O z)‖ ≤ 1) (y : O) : ‖ι y‖ ≤ 1 := by sorry
