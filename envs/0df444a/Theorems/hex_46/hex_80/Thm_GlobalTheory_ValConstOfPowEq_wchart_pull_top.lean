-- Prove2me | Theorems.hex_46.hex_80.Thm_GlobalTheory_ValConstOfPowEq_wchart_pull_top
-- name    : GlobalTheory.ValConstOfPowEq.wchart_pull_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:32.222492+00:00
-- url     : https://prove2.me/theorems/46803104-16eb-5d30-86c7-fa07c4636bdc
-- title:
--   Val Const Of Pow Eq: wchart pull top
-- statement:
--   The Val Const Of Pow Eq construction uses the wchart pull top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L54-L59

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
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.ValConstOfPowEq.wchart_pull_top (L : LB X) (q : Y ⟶ X) (i : L.ι) (h : q ⁻¹ᵁ L.U i = ⊤) :
    ⊤ ≤ LB.wchart L (fun _ : PUnit => q) (fun _ => i) := by sorry
