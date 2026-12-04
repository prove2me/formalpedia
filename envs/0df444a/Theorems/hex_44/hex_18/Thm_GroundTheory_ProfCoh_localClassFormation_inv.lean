-- Prove2me | Theorems.hex_44.hex_18.Thm_GroundTheory_ProfCoh_localClassFormation_inv
-- name    : GroundTheory.ProfCoh.localClassFormation_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:22:08.420581+00:00
-- url     : https://prove2.me/theorems/441889dc-927e-5570-9c90-317d5a1113b2
-- title:
--   Prof Coh: local Class Formation inv
-- statement:
--   The Prof Coh construction uses the local Class Formation inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormationAlt.lean#L190-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormationAlt.lean#L190-L192

import Mathlib
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  [ValuativeRel Ksep] [TopologicalSpace Ksep] [IsValuativeTopology Ksep] [ValuativeExtension K Ksep]

theorem GroundTheory.ProfCoh.localClassFormation_inv (U : OpenSubgroup Gal(Ksep/K)) :
    (localClassFormation K Ksep).inv U = localInv K Ksep U := by sorry
