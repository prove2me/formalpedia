-- Prove2me | Theorems.hex_25.hex_66.Thm_GlobalTheory_SubQuotChTwo_mdbar_homDel
-- name    : GlobalTheory.SubQuotChTwo.mdbar_homDel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:22.343379+00:00
-- url     : https://prove2.me/theorems/256621dd-280f-557c-91ef-50d04bf8ab2e
-- title:
--   Sub Quot Ch Two: mdbar hom Del
-- statement:
--   The Sub Quot Ch Two construction uses the mdbar hom Del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L51-L67

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotChTwo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m n : Type} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.SubQuotChTwo.mdbar_homDel {A : V → Matrix m m ℂ} {B : V → Matrix n n ℂ} {T : V → Matrix n m ℂ} {z : V}
    (hA : MContDiffAt 2 A z) (hAu : IsUnit (A z).det) (hB : MContDiffAt 2 B z)
    (hBu : IsUnit (B z).det) (hT : MContDiffAt 2 T z) (ξ η : V) :
    mdbar (fun x => homDel A B T x ξ) z η =
      homDel A B (fun x => mdbar T x η) z ξ - curv B z ξ η * T z + T z * curv A z ξ η := by sorry
