-- Prove2me | solution 1 for GlobalTheory.DiscSpec.ByClassModel.isSimpleModule_toOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:29.545584+00:00
-- url     : https://prove2.me/submissions/d6aab274-4eb9-4c71-a3bd-ae589105fe34

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {M O : Type} [AddCommGroup M] [Module ℂ M] (A : O → Module.End ℂ M)
namespace GlobalTheory.DiscSpec.ByClassModel
theorem _root_.solution {V : Submodule ℂ M} (hV : IsIrr A V) :
    IsSimpleModule (Algebra.adjoin ℂ (Set.range A)) (toOp A V hV.1) := by
  refine isSimpleModule_iff_isAtom.2 ⟨fun h => hV.2.1 (eq_bot_iff.2 fun φ hφ => h.le hφ), fun W hW => ?_⟩
  rcases hV.2.2 (W.restrictScalars ℂ) (fun φ hφ => hW.le hφ) (fun o φ hφ =>
    W.smul_mem (⟨A o, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range A)) hφ) with h | h
  · exact eq_bot_iff.2 fun φ hφ => h.le hφ
  · exact absurd (fun φ hφ => h.ge hφ) hW.not_ge
end GlobalTheory.DiscSpec.ByClassModel
