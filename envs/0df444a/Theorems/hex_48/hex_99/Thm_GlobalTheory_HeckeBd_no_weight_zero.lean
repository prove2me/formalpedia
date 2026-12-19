-- Prove2me | Theorems.hex_48.hex_99.Thm_GlobalTheory_HeckeBd_no_weight_zero
-- name    : GlobalTheory.HeckeBd.no_weight_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:38:22.878101+00:00
-- url     : https://prove2.me/theorems/48994326-1852-5326-925b-5124930b15b5
-- title:
--   Hecke Bd: no weight zero
-- statement:
--   The Hecke Bd construction uses the no weight zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L20-L37

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section
open GlobalTheory GlobalTheory.HeckeBd

theorem GlobalTheory.HeckeBd.no_weight_zero (g : Newform 0) : False := by sorry
