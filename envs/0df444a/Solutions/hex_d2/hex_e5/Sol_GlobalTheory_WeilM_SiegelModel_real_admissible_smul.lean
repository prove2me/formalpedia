-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.real_admissible_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:55.64737+00:00
-- url     : https://prove2.me/submissions/9ef22e13-68c3-424a-8160-613f290eef07

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution (κ : Type) [Fintype κ] (a : ℂ) : ∀ l ∈ realClass.adm κ, a • l ∈ realClass.adm κ :=
  fun _ ⟨T, hT⟩ => ⟨a • T, fun f => congrArg (a • ·) (hT f)⟩
end GlobalTheory.WeilM.SiegelModel
