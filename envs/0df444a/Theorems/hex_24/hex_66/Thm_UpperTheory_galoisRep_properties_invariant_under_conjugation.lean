-- Prove2me | Theorems.hex_24.hex_66.Thm_UpperTheory_galoisRep_properties_invariant_under_conjugation
-- name    : UpperTheory.galoisRep_properties_invariant_under_conjugation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:14:53.312438+00:00
-- url     : https://prove2.me/theorems/24668c6f-4780-5c2c-aa74-7d3467a94d87
-- title:
--   Upper Theory: galois Rep properties invariant under conjugation
-- statement:
--   The Upper Theory construction uses the galois Rep properties invariant under conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GaloisRepPropertiesInvariantUnderConjugation.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GaloisRepPropertiesInvariantUnderConjugation.lean#L73-L83

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisRepPropertiesInvariantUnderConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.S2

theorem UpperTheory.galoisRep_properties_invariant_under_conjugation :
    UpperTheory.V.Sd.S2.MixConj := by sorry
