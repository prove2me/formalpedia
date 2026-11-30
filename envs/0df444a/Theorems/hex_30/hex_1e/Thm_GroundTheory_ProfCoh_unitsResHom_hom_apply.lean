-- Prove2me | Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
-- name    : GroundTheory.ProfCoh.unitsResHom_hom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:39:16.029724+00:00
-- url     : https://prove2.me/theorems/301ececa-4a9d-5f3b-a2d7-b23b10c2ac0b
-- title:
--   Prof Coh: units Res Hom hom apply
-- statement:
--   The Prof Coh construction uses the units Res Hom hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L40-L43

import Mathlib
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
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
open CategoryTheory GroundTheory.LocalField ValuativeRel
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']

theorem GroundTheory.ProfCoh.unitsResHom_hom_apply (x : Additive Lˣ) :
    ((Additive.toMul ((unitsResHom K K' L L').hom x) : L'ˣ) : L') =
      algebraMap L L' (x.toMul : L) := by sorry

attribute [defeq] GroundTheory.ProfCoh.unitsResHom_hom_apply
