-- Prove2me | solution 1 for GlobalTheory.CommonQuot.surj_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:15.715207+00:00
-- url     : https://prove2.me/submissions/1fcf45d3-279e-4650-ae0f-577dd59edf35

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_63.hex_cd.Thm_GlobalTheory_CommonQuot_gen_le
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution {X Y : GKMod p q} (f : X.V →ₗ[ℂ] Y.V) (hfe : ∀ Z x, f (X.act Z x) = Y.act Z (f x))
    {x0 : X.V} (hgen : genSub Y.act {f x0} = ⊤) : Function.Surjective f := by
  have : LinearMap.range f = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact gen_le _ (LinearMap.mem_range.2 ⟨x0, rfl⟩)
      (by rintro Z _ ⟨x, rfl⟩; exact ⟨X.act Z x, hfe Z x⟩)
  exact LinearMap.range_eq_top.1 this
end GlobalTheory.CommonQuot
