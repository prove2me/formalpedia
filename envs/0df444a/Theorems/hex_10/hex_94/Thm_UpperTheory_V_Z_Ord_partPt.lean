-- Prove2me | Theorems.hex_10.hex_94.Thm_UpperTheory_V_Z_Ord_partPt
-- name    : UpperTheory.V.Z.Ord.partPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:26:52.792413+00:00
-- url     : https://prove2.me/theorems/10944c39-c792-5a46-8a6a-cc97f2d305c1
-- title:
--   Ord: part Pt
-- statement:
--   The Ord construction uses the part Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/PartPt.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/PartPt.lean#L37-L52

import Definitions.hex_54.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_CoreOrdAlt
import Definitions.hex_c1.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PartAct0
import Batteries.Tactic.OpenPrivate
import Definitions.hex_9e.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_PartPt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Ord
set_option maxHeartbeats 800000

theorem UpperTheory.V.Z.Ord.partPt : GlobalTheory.Mem.LiteralAutomorphy.LitN → PartPt := by sorry
