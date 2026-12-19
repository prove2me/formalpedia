-- Prove2me | Theorems.hex_26.hex_63.Thm_UpperTheory_V_Af_newformAutR
-- name    : UpperTheory.V.Af.newformAutR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:59:52.926468+00:00
-- url     : https://prove2.me/theorems/2663569d-038f-56f7-adea-7eaaca5ca665
-- title:
--   Af: newform Aut R
-- statement:
--   The Af construction uses the newform Aut R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/NewformAut.lean#L69-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/NewformAut.lean#L69-L112

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_8a.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UpQuad
import Definitions.hex_f3.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp
open UpperTheory.V.Af
open scoped Matrix
open UpperTheory.V.Af.NewformAutomorphy

theorem UpperTheory.V.Af.newformAutR :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.NewformAutR := by sorry
