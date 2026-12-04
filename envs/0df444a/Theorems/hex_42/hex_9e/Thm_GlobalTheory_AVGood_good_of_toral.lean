-- Prove2me | Theorems.hex_42.hex_9e.Thm_GlobalTheory_AVGood_good_of_toral
-- name    : GlobalTheory.AVGood.good_of_toral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:43:40.310742+00:00
-- url     : https://prove2.me/theorems/429e5be7-3321-51c5-9c44-91d133c7dd38
-- title:
--   AVGood: good of toral
-- statement:
--   The AVGood construction uses the good of toral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedNeBotOfMemSupport.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedNeBotOfMemSupport.lean#L19-L21

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralAndGoodOfIsSpherical
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.AVGood
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.AVGood.good_of_toral {x : IrrGL k} (h : Toral x) : Good x := by sorry
