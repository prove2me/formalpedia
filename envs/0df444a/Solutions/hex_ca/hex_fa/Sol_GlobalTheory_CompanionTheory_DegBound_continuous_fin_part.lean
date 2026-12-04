-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.continuous_fin_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:37:25.945758+00:00
-- url     : https://prove2.me/submissions/e05fd4be-81e4-44a8-998d-a7c275e6ae65

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_d7.hex_95.Thm_GlobalTheory_CompanionTheory_DegBound_isOpen_intGA
import Theorems.hex_91.hex_2b.Thm_GlobalTheory_CompanionTheory_DegBound_one_mem_intGA
import Theorems.hex_88.hex_59.Thm_GlobalTheory_CompanionTheory_DegBound_nF_eq_of_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (hF : MulF) (C : Matrix (Fin n) (Fin k) (Ad E)) :
    Continuous fun x : GA E n => ∑ᶠ w, Real.log (nF (((x⁻¹ : GA E n).val * C).map (cW w))) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hc : ContinuousAt (fun x : GA E n => x₀⁻¹ * x) x₀ := (continuous_const.mul continuous_id).continuousAt
  have hm : intGA E n ∈ 𝓝 (x₀⁻¹ * x₀) := by
    rw [inv_mul_cancel]
    exact isOpen_intGA.mem_nhds one_mem_intGA
  have hnb : ∀ᶠ x in 𝓝 x₀, x₀⁻¹ * x ∈ intGA E n := hc hm
  refine ContinuousAt.congr (continuousAt_const (y := ∑ᶠ w, Real.log (nF (((x₀⁻¹ : GA E n).val * C).map (cW w))))) ?_
  filter_upwards [hnb] with x hx
  exact finsum_congr fun w => by rw [nF_eq_of_mem hF w x₀ x hx C]
end GlobalTheory.CompanionTheory.DegBound
