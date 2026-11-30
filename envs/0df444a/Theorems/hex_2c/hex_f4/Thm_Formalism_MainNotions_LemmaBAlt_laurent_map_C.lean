-- Prove2me | Theorems.hex_2c.hex_f4.Thm_Formalism_MainNotions_LemmaBAlt_laurent_map_C
-- name    : Formalism.MainNotions.LemmaBAlt.laurent_map_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:02:19.400021+00:00
-- url     : https://prove2.me/theorems/2cf44658-fa68-4240-978d-3c84bfbc0e39
-- title:
--   Lemma BAlt: laurent map C
-- statement:
--   The Lemma BAlt construction uses the laurent map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L96-L98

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
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)

theorem Formalism.MainNotions.LemmaBAlt.laurent_map_C (x : GLCoord R n) : laurentBaseChange φ n (LaurentPolynomial.C x) = LaurentPolynomial.C (coordinateMap φ n x) := by sorry
