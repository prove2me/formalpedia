-- Prove2me | Theorems.hex_30.hex_54.Thm_UpperTheory_V_SmallClassNumbers_classNumber_three
-- name    : UpperTheory.V.SmallClassNumbers.classNumber_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:20.789491+00:00
-- url     : https://prove2.me/theorems/3054d46e-3bf9-54f1-85fb-3d1a53207e09
-- title:
--   Small Class Numbers: class Number three
-- statement:
--   The Small Class Numbers construction uses the class Number three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L32-L42

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers

theorem UpperTheory.V.SmallClassNumbers.classNumber_three : classNumber (Kstar 3) = 1 := by sorry
