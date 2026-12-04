-- Prove2me | Theorems.hex_18.hex_ee.Thm_GroundTheory_PAdicHodge_restrictNormalHom_mem_of_le
-- name    : GroundTheory.PAdicHodge.restrictNormalHom_mem_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:25:28.854931+00:00
-- url     : https://prove2.me/theorems/18ee19c1-bd3b-4405-82f9-ad2732b57e23
-- title:
--   PAdic Hodge: restrict Normal Hom mem of le
-- statement:
--   The PAdic Hodge construction uses the restrict Normal Hom mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsUpper.lean#L44-L51

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {K Ω}

theorem GroundTheory.PAdicHodge.restrictNormalHom_mem_of_le {M M' : FiniteGaloisIntermediateField K Ω}
    (h : (M : IntermediateField K Ω) ≤ M') {u : ℝ} {σ : Gal(Ω/K)}
    (hσ : AlgEquiv.restrictNormalHom (M' : IntermediateField K Ω) σ ∈
      upperRamificationGroup K (M' : IntermediateField K Ω) u) :
    AlgEquiv.restrictNormalHom (M : IntermediateField K Ω) σ ∈
      upperRamificationGroup K (M : IntermediateField K Ω) u := by sorry
