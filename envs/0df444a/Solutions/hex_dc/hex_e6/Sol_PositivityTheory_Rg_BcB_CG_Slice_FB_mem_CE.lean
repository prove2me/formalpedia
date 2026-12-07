-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.Slice.FB_mem_CE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:32:42.258907+00:00
-- url     : https://prove2.me/submissions/c25c5619-ea68-447d-bdd6-cda943003710

import Definitions.hex_15.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSliceB
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Definitions.hex_4f.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtB
import Theorems.hex_68.hex_93.Thm_PositivityTheory_Rg_BcB_CG_Slice_FB_eq_act
import Theorems.hex_aa.hex_48.Thm_PositivityTheory_Rg_BcB_CG_Slice_continuousOn_FtB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_CompanionTheory_RCalc_mul_mem_GLs
import Theorems.hex_fe.hex_ea.Thm_GlobalTheory_CompanionTheory_RCalc_unitary_mem_GLs
import Theorems.hex_d7.hex_01.Thm_GlobalTheory_CompanionTheory_WaveAll_mul_mem_GLs
import Theorems.hex_89.hex_53.Thm_GlobalTheory_CompanionTheory_WaveAll_unitary_mem_GLs
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_mul_mem_GLs
import Theorems.hex_31.hex_6d.Thm_GlobalTheory_CompanionTheory_WaveKer_unitary_mem_GLs
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_bf.hex_05.Thm_PositivityTheory_Rg_BcB_CG_GelP_act_mem_CE_of_mult
import Theorems.hex_08.hex_3c.Thm_PositivityTheory_Rg_BcB_CG_mul_mem_GLs
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical InnerProductSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.Slice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
variable [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] {μa : Measure (G a)} [μa.IsHaarMeasure]
  {μb : Measure (G b)} [μb.IsHaarMeasure] {ν : Measure (Hf E a b)} [ν.IsHaarMeasure]
namespace PositivityTheory.Rg.BcB.CG.Slice
theorem _root_.solution (hF : CompatFub) (D : Dom E a b) (hC : Compat D μa μb ν) (v : InfinitePlace E) (ka : Kers Ma)
    (kb : Kers Mb) (ψ : Matrix κ κ (Hf E a b → ℂ)) (f : Io Ma Mb κ → H E a b → ℂ) (hT : IsTestM (tens ka kb ψ))
    (hf : ∀ i, Continuous (f i))
    (hka : ∀ w, Continuous (fun t : G a => ka w t.val) ∧ HasCompactSupport (fun t : G a => ka w t.val))
    (hkb : ∀ w, Continuous (fun t : G b => kb w t.val) ∧ HasCompactSupport (fun t : G b => kb w t.val))
    (hψ : IsFinM ψ) {c : ℂ} (hc : c ≠ 0) (hrep : conv D.μ (tens ka kb ψ) f = c • f) {val : Inf b → ℂ} {T : ℝ}
    (hkv : IsMult μb (Mb v) (kb v) val T) (i : Io Ma Mb κ) (m₁ : GA E a) (y : GA E b) :
    FB v μa μb ν ka kb ψ f i m₁ y ∈ CE (Mb v) := by
  have hA := GelP.act_mem_CE_of_mult μb hkv
    (continuousOn_FtB (μa := μa) (μb := μb) (ν := ν) v ka kb ψ f hf hka hkb hψ i (i.1.2 v) m₁ y)
  letI : NormedAddCommGroup (Mat b) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Mat b) := Matrix.normedSpace
  refine ⟨(hA.1.const_smul c⁻¹).congr fun x hx =>
    FB_eq_act hF D hC v ka kb ψ f hT hf hka hkb hψ hc hrep i (i.1.2 v) m₁ y hx, ?_⟩
  intro g hg k
  have hgk : g * k.1 ∈ GLs b := GlobalTheory.CompanionTheory.WaveAll.mul_mem_GLs hg (GlobalTheory.CompanionTheory.WaveAll.unitary_mem_GLs k)
  rw [FB_eq_act hF D hC v ka kb ψ f hT hf hka hkb hψ hc hrep i (i.1.2 v) m₁ y hgk,
    FB_eq_act hF D hC v ka kb ψ f hT hf hka hkb hψ hc hrep i (i.1.2 v) m₁ y hg, hA.2 g hg k, map_smul]
end PositivityTheory.Rg.BcB.CG.Slice
