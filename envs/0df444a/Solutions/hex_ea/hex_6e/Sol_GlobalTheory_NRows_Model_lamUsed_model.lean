-- Prove2me | solution 1 for GlobalTheory.NRows.Model.lamUsed_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:42.950158+00:00
-- url     : https://prove2.me/submissions/65c32c0b-e590-4062-b558-951960fd7db0

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_f8.hex_65.Thm_GlobalTheory_NRows_Model_lamUsed_of_id
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution : ∃ D : D7, LamUsed D ∧ PartNe D :=
  ⟨GlobalTheory.Core.Int.Inhab.recOne, lamUsed_of_id _
    (fun _ _ f => congrArg (fun g => g f) (LinearMap.adjoint_id (𝕜 := ℂ) (E := Formalism.BasicNotions.Examples₂.NZ.En 1))) (fun _ _ _ => rfl),
    by decide, (), fun _ => ⟨Formalism.BasicNotions.Examples₂.NZ.eb 1 0,
      (show Formalism.BasicNotions.Examples₂.NZ.eb 1 0 ∈ Submodule.span ℂ (Formalism.BasicNotions.Examples₂.NZ.eb 1 '' {_σ | () = ()}) from
        Submodule.subset_span ⟨0, rfl, rfl⟩),
      (Formalism.BasicNotions.Examples₂.NZ.eb 1).toBasis.ne_zero 0⟩⟩
end GlobalTheory.NRows.Model
