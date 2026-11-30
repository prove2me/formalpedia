-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.hasDerivAt_conj_exp_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:26:38.607951+00:00
-- url     : https://prove2.me/submissions/e25730ca-18b8-452c-8701-5f8b6edbde2c

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Theorems.hex_fe.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_inv_mul_self_of_mem_indefiniteUnitary
import Theorems.hex_06.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_isUnit_of_mem_indefiniteUnitary
import Theorems.hex_fb.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_inG_conj_unitary
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ∈ smD ε σ) {g X : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (hX : inG ε X) :
    HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹))) (σ g w))
      (σ g ((actM (smE ε σ) X ⟨w, hw⟩ : smD ε σ) : H)) 0 := by
  have hgX : inG ε (g * X * g⁻¹) := inG_conj_unitary hg hX
  have hd := (isDerivedOn_smE hσ).deriv X hX ⟨w, hw⟩
  have hfun : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹))) (σ g w)) =
      fun t : ℝ => σ g (σ (NormedSpace.exp ((t : ℂ) • X)) w) := by
    funext t
    have hm : NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹)) * g = g * NormedSpace.exp ((t : ℂ) • X) := by
      rw [show (t : ℂ) • (g * X * g⁻¹) = g * ((t : ℂ) • X) * g⁻¹ by
          rw [Matrix.mul_smul, Matrix.smul_mul],
        Matrix.exp_conj g _ (isUnit_of_mem_indefiniteUnitary hg), Matrix.mul_assoc, inv_mul_self_of_mem_indefiniteUnitary hg, Matrix.mul_one]
    have h1 := hσ.1.2 _ (exp_smul_mem_UJset hgX t) g hg
    have h2 := hσ.1.2 g hg _ (exp_smul_mem_UJset hX t)
    rw [hm] at h1
    exact congrArg (fun L : H →L[ℂ] H => L w) (h1.symm.trans h2)
  rw [hfun]
  exact ((σ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
