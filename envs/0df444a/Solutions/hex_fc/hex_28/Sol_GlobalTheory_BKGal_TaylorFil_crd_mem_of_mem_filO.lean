-- Prove2me | solution 1 for GlobalTheory.BKGal.TaylorFil.crd_mem_of_mem_filO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:01.470483+00:00
-- url     : https://prove2.me/submissions/45f33a65-21ec-424a-8b98-e9eda64095b3

import Mathlib
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_43.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisToBcrisMemFiltrationOfLadicApprox
import Theorems.hex_4e.hex_d7.Thm_P2M_GlobalTheory_BKGal_TaylorFil___smul_mem_FilD_4d3fcfa56e2d
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_BKGal_TaylorFil_crd_smul_eq
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Decompl.crd_tmul



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.BKGal.XiFil GlobalTheory.BKGal.TaylorFil
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.TaylorFil
open GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] {I : Type} [Fintype I] (b : Module.Basis I ℤ_[l] O)
namespace GlobalTheory.BKGal.TaylorFil
theorem _root_.solution (C : GlobalTheory.MemLoc.Core l) {n : ℤ} {w : OB l O} (hw : w ∈ filO O C n)
    (i : I) : C.ι (crd b i w) ∈ Per.FilD l n := by
  induction hw using Submodule.span_induction generalizing i with
  | mem w hw =>
    obtain ⟨β, hβ, rfl⟩ := hw
    rw [crd_tmul]
    exact ι_smul_mem_FilD C _ hβ
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [map_add, map_add]; exact add_mem (h i) (h' i)
  | smul o w _ h =>
    rw [crd_smul_eq, map_sum]
    exact Submodule.sum_mem _ fun k _ => ι_smul_mem_FilD C _ (h k)
end GlobalTheory.BKGal.TaylorFil
