-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.pull_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:25:34.756053+00:00
-- url     : https://prove2.me/submissions/1a66de71-df97-478f-ae1a-adb0c9c7471b

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_a8.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_pull_spec1
import Theorems.hex_d5.hex_20.Thm_P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89
import Theorems.hex_9f.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_rkK_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_b7.Thm_Formalism_HN_rerealize
import Theorems.hex_85.hex_65.Thm_Formalism_LFunctionChainParameters_LLcv_span_le_locS
import Theorems.hex_7f.hex_d4.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_fg_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution : PullSpec := by
  intro K _ _ _ B W κ _ _ _ _ _ _ c f hB hf
  obtain ⟨h1, h2, h3⟩ := pull_spec1 B c f hB hf
  have hf' : Function.Injective (f.restrictScalars (𝓞 K)) := hf
  have hfg : B.L.FG → (pull B c f).L.FG := by
    intro hL
    apply Submodule.fg_of_fg_map_injective (f.restrictScalars (𝓞 K)) hf'
    show ((B.L.comap (f.restrictScalars (𝓞 K))).map (f.restrictScalars (𝓞 K))).FG
    rw [map_comap_eq']
    exact Formalism.LFunctionChainParameters.slopeLatticeData.fg_of_le hL inf_le_left
  refine ⟨h1, h2, h3, fun hL => ?_, fun hG => ⟨h1, hfg hG.2.1, ?_⟩⟩
  · obtain ⟨-, -, r3, r4, r5, -, -⟩ := rerealize K W κ B.V B.ι (pull B c f).b (pull B c f).X B.b B.X f
      h1 hB hf (fun v x => (h3 v x).symm) (pull B c f).L (hfg hL)
    have hm : (pull B c f).L.map (f.restrictScalars (𝓞 K)) =
        B.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K) := map_comap_eq' f B.L
    rw [hm] at r3 r4 r5
    refine ⟨hfg hL, ?_, ?_, ?_, ?_⟩
    · show rkK (pull B c f).L = rkK (B.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K))
      rw [← hm, rkK_map f hf]
    · show muDef (pull B c f).b (pull B c f).X (pull B c f).L =
        muDef B.b B.X (B.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K))
      unfold muDef; rw [r3]
    · show muMaxDef (pull B c f).b (pull B c f).X (pull B c f).L =
        muMaxDef B.b B.X (B.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K))
      unfold muMaxDef; rw [r4]
    · show muMinDef (pull B c f).b (pull B c f).X (pull B c f).L =
        muMinDef B.b B.X (B.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K))
      unfold muMinDef; rw [r5]
  · rw [eq_top_iff]
    intro x _
    have hx : f x ∈ Submodule.span K (B.L : Set B.V) := by rw [hG.2.2]; trivial
    obtain ⟨d, hd, hdx⟩ := Formalism.LFunctionChainParameters.LLcv.span_le_locS B.L hx
    have hd0 : algebraMap (𝓞 K) K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have h4 : d • x ∈ (pull B c f).L := by
      show (f.restrictScalars (𝓞 K)) (d • x) ∈ B.L
      rw [map_smul]
      exact hdx
    have h5 : x = (algebraMap (𝓞 K) K d)⁻¹ • (d • x) := by
      rw [← algebraMap_smul K d x, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    rw [h5]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h4)
end Formalism.L2.GlobalTheoryTheory.HLatOps
