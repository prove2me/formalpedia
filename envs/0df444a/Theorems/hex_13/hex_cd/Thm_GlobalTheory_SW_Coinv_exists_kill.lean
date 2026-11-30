-- Prove2me | Theorems.hex_13.hex_cd.Thm_GlobalTheory_SW_Coinv_exists_kill
-- name    : GlobalTheory.SW.Coinv.exists_kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:30.451172+00:00
-- url     : https://prove2.me/theorems/13cddbe6-adbd-5fea-aa9d-8f85325a87cb
-- title:
--   Coinv: exists kill
-- statement:
--   The Coinv construction uses the exists kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaTestFunctionNoCoinvariantsIsotropic.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaTestFunctionNoCoinvariantsIsotropic.lean#L15-L43

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Coinv

theorem GlobalTheory.SW.Coinv.exists_kill {G ι : Type} [AddCommGroup G] (B : AddSubgroup G) (t : Finset ι)
    (χ : ι → G → ℂ) (h0 : ∀ i, χ i 0 = 1) (hm : ∀ i u v, χ i (u + v) = χ i u * χ i v)
    (hne : ∀ i ∈ t, ∃ v ∈ B, χ i v ≠ 1) :
    ∃ (s : Finset G) (a : G → ℂ), (∀ v ∈ s, v ∈ B) ∧ ∑ v ∈ s, a v ≠ 0 ∧
      ∀ i ∈ t, ∑ v ∈ s, a v * χ i v = 0 := by sorry
