-- Prove2me | Theorems.hex_3d.hex_ae.Thm_GroundTheory_ProfCoh_coe_infLocalDecompHom
-- name    : GroundTheory.ProfCoh.coe_infLocalDecompHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:09:27.753193+00:00
-- url     : https://prove2.me/theorems/3dae9b37-112d-573d-90a4-f230aa2aca40
-- title:
--   Prof Coh: coe inf Local Decomp Hom
-- statement:
--   The Prof Coh construction uses the coe inf Local Decomp Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfDefs.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfDefs.lean#L242-L244

import Mathlib
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_84.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfDefs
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global FiniteSubfield
  NumberField.InfinitePlace.Completion
open scoped TensorProduct Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)]
variable [F.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.coe_infLocalDecompHom (σ : Gal(AlgebraicClosure v.Completion/v.Completion)) :
    (infLocalDecompHom ι F σ : Gal(F.1/K.1)) = decompHom v.Completion (infEmbedLevel ι F) σ := by sorry
