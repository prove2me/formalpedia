-- Prove2me | Theorems.hex_47.hex_d6.Thm_GlobalTheory_ValConstOfPowEq_res_top_val
-- name    : GlobalTheory.ValConstOfPowEq.res_top_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:40.188484+00:00
-- url     : https://prove2.me/theorems/47d6c0b8-8f65-535a-ab5a-3e7483233f4c
-- title:
--   Val Const Of Pow Eq: res top val
-- statement:
--   The Val Const Of Pow Eq construction uses the res top val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L192-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L192-L194

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section

theorem GlobalTheory.ValConstOfPowEq.res_top_val {X Y : Scheme.{0}} (g : Y ⟶ X) (k : ⊤ ≤ g ⁻¹ᵁ ⊤) (u : Γ(Y, g ⁻¹ᵁ ⊤)ˣ) :
    ((res k u : Γ(Y, ⊤)ˣ) : Γ(Y, ⊤)) = (u : Γ(Y, g ⁻¹ᵁ ⊤)) := by sorry
