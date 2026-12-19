-- Prove2me | Theorems.hex_21.hex_c4.Thm_UpperTheory_BaseChangeIdentities_speh
-- name    : UpperTheory.BaseChangeIdentities.speh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:08:58.812077+00:00
-- url     : https://prove2.me/theorems/21c4bdbb-f4c9-56a6-9ded-c7d9a757a77a
-- title:
--   Base Change Identities: speh
-- statement:
--   The Base Change Identities construction uses the speh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSwap.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSwap.lean#L14-L14

import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Definitions.hex_97.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowAsc
import Definitions.hex_d0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_5b.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSwap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.BaseChangeIdentities

theorem UpperTheory.BaseChangeIdentities.speh (h : PositivityTheory.Rg.BcN.BaseChangeIsobaricN) : GlobalTheory.BcSpeh.BcSpeh := by sorry
