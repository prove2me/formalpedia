-- Prove2me | Theorems.hex_10.hex_81.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conjPl
-- name    : Formalism.MainNotions.ExistsIdealDenominator.exists_conjPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:21:37.539554+00:00
-- url     : https://prove2.me/theorems/1081046c-b6b8-5abc-8dfa-ecaeb7102cd0
-- title:
--   Exists Ideal Denominator: exists conj Pl
-- statement:
--   The Exists Ideal Denominator construction uses the exists conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GaloisEquivariantKeyFunction.lean#L434-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GaloisEquivariantKeyFunction.lean#L434-L457

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.ExistsIdealDenominator.exists_conjPl (P : HeightOneSpectrum (𝓞 D.host.E)) : ∃ P' : HeightOneSpectrum (𝓞 D.host.E), ConjPl D P P' := by sorry
