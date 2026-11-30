-- Prove2me | Theorems.hex_1b.hex_01.Thm_GroundTheory_ProfCoh_card_residueField_eq_pow
-- name    : GroundTheory.ProfCoh.card_residueField_eq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:35.452983+00:00
-- url     : https://prove2.me/theorems/1b01f716-9c61-5c40-9097-b77103004eac
-- title:
--   Prof Coh: card residue Field eq pow
-- statement:
--   The Prof Coh construction uses the card residue Field eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L67-L71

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
variable [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [ValuativeRel L']
  [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [ValuativeExtension K K']
  [ValuativeExtension K' L'] [ValuativeExtension L L'] [FiniteDimensional K K']
  [FiniteDimensional K' L'] [IsUnramified K' L']

theorem GroundTheory.ProfCoh.card_residueField_eq_pow : Nat.card 𝓀[K'] = Nat.card 𝓀[K] ^ residueDegree K K' := by sorry
