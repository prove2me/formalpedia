-- Prove2me | solution 1 for GlobalTheory.PeriodSpan.exists_block_solution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:19:50.079667+00:00
-- url     : https://prove2.me/submissions/49bb4426-b4e9-495a-8e37-ccfc206816b1

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_a2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernel
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.PeriodSpan
namespace GlobalTheory.PeriodSpan
theorem _root_.solution {g : ℕ} (S : Finset (Fin g)) (A : Matrix (Fin g) (Fin g) ℝ)
    (hA : A.PosDef) (y : Fin g → ℝ) :
    ∃ b : Fin g → ℝ, (∀ k ∈ S, b k = 0) ∧ ∀ k ∉ S, A.mulVec b k = y k := by
  classical
  let T : (Fin g → ℝ) →ₗ[ℝ] (Fin g → ℝ) :=
    LinearMap.pi fun k => if k ∈ S then LinearMap.proj k
      else (LinearMap.proj k).comp A.mulVecLin
  have hT : ∀ b k, T b k = if k ∈ S then b k else A.mulVec b k := by
    intro b k
    by_cases hk : k ∈ S <;> simp [T, hk]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    by_contra hb0
    have hpos := hA.dotProduct_mulVec_pos hb0
    have : star b ⬝ᵥ A.mulVec b = 0 := by
      unfold dotProduct
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 := hT b k
      rw [hb] at h1
      by_cases hk : k ∈ S
      · simp only [hk, if_true, Pi.zero_apply] at h1
        simp [← h1]
      · simp only [hk, if_false, Pi.zero_apply] at h1
        simp [← h1]
    exact hpos.ne' this
  obtain ⟨b, hb⟩ := LinearMap.surjective_of_injective hinj
    (fun k => if k ∈ S then 0 else y k)
  refine ⟨b, fun k hk => ?_, fun k hk => ?_⟩
  · have := hT b k
    rw [hb] at this
    simpa [hk] using this.symm
  · have := hT b k
    rw [hb] at this
    simpa [hk] using this.symm
end GlobalTheory.PeriodSpan
