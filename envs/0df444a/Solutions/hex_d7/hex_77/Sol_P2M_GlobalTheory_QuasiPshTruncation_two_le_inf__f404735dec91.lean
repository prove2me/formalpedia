-- Prove2me | solution 1 for P2M_GlobalTheory_QuasiPshTruncation_two_le_inf__f404735dec91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:05.256213+00:00
-- url     : https://prove2.me/submissions/6997ec7d-3573-4075-846f-5c7503c3b866

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
end GlobalTheory.QuasiPshTruncation
