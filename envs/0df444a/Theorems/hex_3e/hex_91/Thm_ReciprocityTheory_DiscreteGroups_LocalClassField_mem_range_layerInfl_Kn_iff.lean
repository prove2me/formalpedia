-- Prove2me | Theorems.hex_3e.hex_91.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_range_layerInfl_Kn_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.mem_range_layerInfl_Kn_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:25:26.690679+00:00
-- url     : https://prove2.me/theorems/3e914c48-bb04-5f94-a6ce-2b5410dfa90d
-- title:
--   Local Class Field: mem range layer Infl Kn iff
-- statement:
--   The Local Class Field construction uses the mem range layer Infl Kn iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InflationH2InjectiveOfSameRamification.lean#L205-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InflationH2InjectiveOfSameRamification.lean#L205-L228

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.mem_range_layerInfl_Kn_iff (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (x : (urT p K).H 2) :
    x ∈ LinearMap.range ((layerInfl (K := K) (L := Kn p K n) (L' := MaximalUnramifiedExtension p K) (Kn_le_Kur hn)).hom.H 2) ↔ n • x = 0 := by sorry
