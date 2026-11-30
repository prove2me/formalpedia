-- Prove2me | solution 1 for GlobalTheory.ClassFin.SiegelBound.Bdd.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:04.878358+00:00
-- url     : https://prove2.me/submissions/d2735d9b-2e38-4997-8d64-5f8b9983fae1

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Theorems.hex_bf.hex_b9.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin.SiegelBound
namespace Bdd
theorem _root_.solution {F : T → Matrix ι ι ℂ} (hF : Bdd F) {f : Matrix ι ι ℂ → Matrix ι ι ℂ} (hf : Continuous f) :
    Bdd fun t => f (F t) := by
  obtain ⟨C, hC⟩ := hF.cont (f := fun y => ∑ i, ∑ j, ‖f y i j‖) (by fun_prop)
  refine ⟨C, fun t i j => le_trans ?_ (hC t)⟩
  calc ‖f (F t) i j‖ ≤ ∑ j, ‖f (F t) i j‖ :=
        Finset.single_le_sum (f := fun j => ‖f (F t) i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ‖f (F t) i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
end Bdd
end GlobalTheory.ClassFin.SiegelBound
