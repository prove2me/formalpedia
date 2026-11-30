-- Prove2me | Theorems.hex_19.hex_5b.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_toAdd_deg_mem_multiples
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.toAdd_deg_mem_multiples
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:34:51.887935+00:00
-- url     : https://prove2.me/theorems/195bcd69-98b0-4b42-bb89-d9c9509ddf7f
-- title:
--   Class Field Data: to Add deg mem multiples
-- statement:
--   The Class Field Data construction uses the to Add deg mem multiples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/CoeNormEqProdSmulNorm.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/CoeNormEqProdSmulNorm.lean#L143-L147

import Mathlib
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_4d.hex_5b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Reciprocity
import Definitions.hex_09.hex_f7.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_CoeNormEqProdSmulNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger
variable {G : Type*} [Group G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
open GroundTheory.LocalField.Abstract.ClassFieldData
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {D : ClassFieldData G A} {K L : OpenSubgroup G}
omit [TotallyDisconnectedSpace G]

theorem GroundTheory.LocalField.Abstract.ClassFieldData.toAdd_deg_mem_multiples (K : OpenSubgroup G) {k : G} (hk : k ∈ (K : Subgroup G)) :
    Multiplicative.toAdd (D.deg k) ∈ multiples (inertiaDegree D.deg K) := by sorry
