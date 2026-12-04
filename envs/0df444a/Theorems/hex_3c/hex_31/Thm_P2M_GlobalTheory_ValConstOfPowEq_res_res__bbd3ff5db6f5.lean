-- Prove2me | Theorems.hex_3c.hex_31.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_res__bbd3ff5db6f5
-- name    : P2M_GlobalTheory_ValConstOfPowEq_res_res__bbd3ff5db6f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:21:30.994028+00:00
-- url     : https://prove2.me/theorems/3c31b838-da87-598a-9e0a-7d98b621a7af
-- title:
--   P2 M Global Theory Val Const Of Pow Eq res res  bbd3ff5db6f5: P2 M Global Theory Val Const Of Pow Eq res res  bbd3ff5db6f5
-- statement:
--   The P2 M Global Theory Val Const Of Pow Eq res res  bbd3ff5db6f5 construction uses the P2 M Global Theory Val Const Of Pow Eq res res  bbd3ff5db6f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L16-L21

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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

theorem P2M_GlobalTheory_ValConstOfPowEq_res_res__bbd3ff5db6f5 {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (x : Γ(X, U)ˣ) :
    res k (res h x) = res (k.trans h) x := by sorry

alias «GlobalTheory».«ValConstOfPowEq».«res_res'» := P2M_GlobalTheory_ValConstOfPowEq_res_res__bbd3ff5db6f5
