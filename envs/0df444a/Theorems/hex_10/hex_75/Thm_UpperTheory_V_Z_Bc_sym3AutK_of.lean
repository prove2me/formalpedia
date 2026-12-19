-- Prove2me | Theorems.hex_10.hex_75.Thm_UpperTheory_V_Z_Bc_sym3AutK_of
-- name    : UpperTheory.V.Z.Bc.sym3AutK_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:37:26.732118+00:00
-- url     : https://prove2.me/theorems/1075f7ad-979b-5c5f-9252-2a8a59f2c4c0
-- title:
--   Bc: sym3 Aut K of
-- statement:
--   The Bc construction uses the sym3 Aut K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/SymmetricCubeUnits/Sym3AutKOf.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/SymmetricCubeUnits/Sym3AutKOf.lean#L39-L40

import Definitions.hex_4a.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
import Definitions.hex_66.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_IsAutQ
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf
import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc

theorem UpperTheory.V.Z.Bc.sym3AutK_of (h : UpAll) (ha : Lit.SymmetricCubeAutomorphyOverRationals) : Sym3AutK := by sorry
