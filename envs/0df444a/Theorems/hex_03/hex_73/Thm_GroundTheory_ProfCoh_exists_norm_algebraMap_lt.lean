-- Prove2me | Theorems.hex_03.hex_73.Thm_GroundTheory_ProfCoh_exists_norm_algebraMap_lt
-- name    : GroundTheory.ProfCoh.exists_norm_algebraMap_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:16.40348+00:00
-- url     : https://prove2.me/theorems/03735ed8-0eb5-550c-bb5d-1f3841b62f3d
-- title:
--   Prof Coh: exists norm algebra Map lt
-- statement:
--   The Prof Coh construction uses the exists norm algebra Map lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L145-L157

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
attribute [local instance] nontriviallyNormedFieldAdicCompletion

theorem GroundTheory.ProfCoh.exists_norm_algebraMap_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ c : K.1, 0 < ‖algebraMap K.1 (v.adicCompletion K.1) c‖ ∧
      ‖algebraMap K.1 (v.adicCompletion K.1) c‖ < ε := by sorry
