-- Prove2me | solution 1 for GlobalTheory.DetHT.Bridge.exists_pow_mul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:39:29.191487+00:00
-- url     : https://prove2.me/submissions/16bd5e1a-703f-4de9-853f-df41a2916538

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackTangentCombination
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToOverSurjective
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTateWeil
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLatHTIffNormTanEvLe
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_LocM_FJ_DVF_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj
open scoped NNReal TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatModel GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.Bridge
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.DetHT.Bridge
theorem _root_.solution {p : ℕ} [Fact p.Prime] {n : ℕ} (a : Fin n → ℂ_[p]) :
    ∃ (k : ℕ) (b : Fin n → 𝓞_ℂ_[p]), ∀ i, algebraMap 𝓞_ℂ_[p] ℂ_[p] (b i) = (p : ℂ_[p]) ^ k * a i := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ l, ‖(p : ℂ_[p]) ^ k * a l‖ ≤ 1 := by
    have (l : Fin n) : ∀ᶠ k : ℕ in Filter.atTop, ‖(p : ℂ_[p]) ^ k * a l‖ ≤ 1 := by
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const (a l)).norm
      rw [zero_mul, norm_zero] at this
      exact this.eventually_le_const zero_lt_one
    exact (Filter.eventually_all.2 this).exists
  exact ⟨k, fun i => ⟨_, (GlobalTheory.PadicComplexHost.mem_iff_norm p _).2 (hk i)⟩, fun _ => rfl⟩
end GlobalTheory.DetHT.Bridge
