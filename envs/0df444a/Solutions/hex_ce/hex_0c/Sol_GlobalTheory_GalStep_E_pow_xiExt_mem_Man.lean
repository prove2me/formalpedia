-- Prove2me | solution 1 for GlobalTheory.GalStep.E_pow_xiExt_mem_Man
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:38.572269+00:00
-- url     : https://prove2.me/submissions/5b9061b9-757a-44a6-a312-d4442dfd48de

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_19.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EPowXiExtMemMan
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_57.hex_07.Thm_GlobalTheory_BK_PhiMod_mem_Man
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_BK_xi_trivialises_invL_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
variable {a : ℕ} [NeZero a] {e : ℕ} [NeZero e] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GalStep
theorem _root_.solution (P : PhiMod O K l e a ι) (α : ℕ) (hα : ∀ v ∈ P.L, E K l e ^ α • v ∈ P.M)
    (w : Vec K a ι) (hw : w ∈ P.Mext (invL l (S O K e))) : E K l e ^ α • P.xiExt w ∈ P.Man := by
  have h1 : P.xiExt w ∈ P.MMl := ((GlobalTheory.BK.xi_trivialises_invL_S O K l e a ι P).2 w).2 hw
  refine P.mem_Man.2 (mem_tot.2 fun τ i => ?_)
  obtain ⟨m, hm, h⟩ := P.mem_extc.1 (mem_tot.1 h1 τ)
  have hc : ∀ k, E K l e ^ α * P.mx τ i k ∈ A O K := fun k => by
    have hv : (Pi.single τ ((P.mx τ).col k) : Vec K a ι) ∈ P.L := mem_tot.2 fun σ => by
      by_cases hσ : σ = τ
      · subst hσ
        rw [Pi.single_eq_same]
        exact Submodule.subset_span ⟨k, rfl⟩
      · rw [Pi.single_eq_of_ne hσ]
        exact zero_mem _
    have h2 := mem_tot.1 (hα _ hv) τ i
    rwa [Pi.smul_apply, Pi.single_eq_same] at h2
  rw [Pi.smul_apply, h, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun k _ => ?_
  rw [← mul_assoc]
  exact mul_mem (invL_S_le_Rpi l e (le_away _ _ (A_le_S l e (hc k)))) (invL_S_le_Rpi l e (hm k))
end GlobalTheory.GalStep
