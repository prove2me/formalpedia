-- Prove2me | solution 1 for GlobalTheory.StdLatDeg.deg_le_zero_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:54.643137+00:00
-- url     : https://prove2.me/submissions/a5bf642a-ac41-406f-8649-b73bfbebafcc

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Theorems.hex_09.hex_bb.Thm_GlobalTheory_StdLatDeg_fg_of_le_stdLat
import Theorems.hex_44.hex_e3.Thm_GlobalTheory_StdLatDeg_deg_le_zero_one
import Theorems.hex_2b.hex_42.Thm_GlobalTheory_StdLatDeg_coord_apply
import Theorems.hex_ae.hex_17.Thm_GlobalTheory_StdLatDeg_map_coord_le
import Theorems.hex_8b.hex_a9.Thm_GlobalTheory_StdLatDeg_gram_sub_posSemidef
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_T_degree_le_kernel_add_image
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a0.hex_b2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_deg_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.StdLatDeg.coord_apply

set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.StdLatDeg
theorem _root_.solution {n : ℕ} (S : Finset (Fin n)) :
    ∀ W : Submodule (𝓞 K) (Fin n → K), W ≤ stdLat K n → (∀ x ∈ W, ∀ k, k ∉ S → x k = 0) →
      deg (stdHerm K n) W ≤ 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro W _ h
    have : W = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext k
      exact h x hx k (by simp)
    rw [this, HadamardFrameExtension.deg_bot]
  | insert i S _ ih =>
    intro W hW h
    have h1 := GlobalTheory.T.degree_le_kernel_add_image K n 1 (stdHerm K n) (stdHerm K 1) (coord K i) 1 one_pos W
      (fg_of_le_stdLat hW) (fun σ r v _ => by simpa using gram_sub_posSemidef i σ v)
    have h2 := ih (W ⊓ (LinearMap.ker (coord K i)).restrictScalars (𝓞 K)) (inf_le_left.trans hW)
      (by
        intro x hx k hk
        rcases eq_or_ne k i with rfl | hki
        · have := congrFun (LinearMap.mem_ker.mp hx.2) 0
          simpa using this
        · exact h x hx.1 k (by simp [hki, hk]))
    have h3 := deg_le_zero_one _ ((Submodule.map_mono hW).trans (map_coord_le (K := K) i))
    rw [Real.log_one, mul_zero] at h1
    linarith
end GlobalTheory.StdLatDeg
