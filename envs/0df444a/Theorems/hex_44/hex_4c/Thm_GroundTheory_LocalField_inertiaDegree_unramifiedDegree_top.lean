-- Prove2me | Theorems.hex_44.hex_4c.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_top
-- name    : GroundTheory.LocalField.inertiaDegree_unramifiedDegree_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:02.07014+00:00
-- url     : https://prove2.me/theorems/444cb57e-672c-59d7-9c76-61567e411e70
-- title:
--   Local Field: inertia Degree unramified Degree top
-- statement:
--   The Local Field construction uses the inertia Degree unramified Degree top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity.lean#L127-L130

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup IntermediateField
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.LocalField.inertiaDegree_unramifiedDegree_top :
    inertiaDegree (unramifiedDegree K Ω) (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) = 1 := by sorry
