-- Prove2me | solution 2 for GlobalTheory.SWQ.FinAnnih.exists_open_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:33.592372+00:00
-- url     : https://prove2.me/submissions/733ead54-1aa9-4c9f-868e-074804c6595a

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_55.hex_1d.Thm_GlobalTheory_SWQ_FinAnnih_basis_nhds
import Theorems.hex_2d.hex_a9.Thm_GlobalTheory_SWQ_FinAnnih_chiF_add
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_SWQ_FinAnnih_continuous_chiF
import Theorems.hex_cf.hex_a7.Thm_GroundTheory_Global_eq_one_of_sq_mem
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) :
    ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧ ∀ h ∈ L, chiF ψ h = 1 := by
  have h0 : chiF ψ 0 = 1 := by
    unfold chiF
    have : pairA F 0 (0 : Af F) = 0 := rfl
    rw [this, AddChar.map_zero_eq_one]
  have hV : chiF ψ ⁻¹' {w : ℂ | ‖w - 1‖ < 1 / 2} ∈ 𝓝 (0 : Af F) := by
    refine (continuous_chiF ψ hψ).continuousAt.preimage_mem_nhds ?_
    refine (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds ?_
    show ‖chiF ψ 0 - 1‖ < 1 / 2
    rw [h0]; norm_num
  have hU : (fun z : Fin 1 → Af F => z 0) ⁻¹' (chiF ψ ⁻¹' {w : ℂ | ‖w - 1‖ < 1 / 2}) ∈ 𝓝 (0 : Fin 1 → Af F) :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds hV
  obtain ⟨L, hLo, -, hL⟩ := basis_nhds _ hU
  refine ⟨L, hLo, fun h hh => ?_⟩
  refine GroundTheory.Global.eq_one_of_sq_mem (s := chiF ψ '' (L : Set (Af F))) ?_ ?_ ⟨h, hh, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x + x, L.add_mem hx hx, by rw [chiF_add, sq]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hL (fun _ => x) fun _ => hx
end GlobalTheory.SWQ.FinAnnih
