-- Prove2me | Theorems.hex_13.hex_ec.Thm_GroundTheory_PAdicHodge_FieldOfNorms_equivFam_one
-- name    : GroundTheory.PAdicHodge.FieldOfNorms.equivFam_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:11.254114+00:00
-- url     : https://prove2.me/theorems/13ec9896-c938-594a-8b87-847f106ebca4
-- title:
--   Field Of Norms: equiv Fam one
-- statement:
--   The Field Of Norms construction uses the equiv Fam one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L50-L51

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
open GroundTheory.PAdicHodge.FieldOfNorms

theorem GroundTheory.PAdicHodge.FieldOfNorms.equivFam_one : equivFam K Ω L (1 : FieldOfNorms K Ω L) = 1 := by sorry
