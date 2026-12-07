-- Prove2me | solution 1 for GlobalTheory.StdPairCone.hasCompactSupport_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:56:22.573127+00:00
-- url     : https://prove2.me/submissions/7a624beb-0689-45a4-aac8-c8ac4dfad9aa

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_d5.Thm_GlobalTheory_Published_SvN_isCompact_int
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_72.hex_24.Thm_GlobalTheory_SplitWeil_isCompact_int
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvStd
attribute [local instance] borelFvStd
noncomputable section
open GlobalTheory GlobalTheory.StdPairCone
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.StdPairCone
theorem _root_.solution {m n : ℕ} (f : Matrix (Fin m) (Fin n) k → ℂ)
    (hf : ∀ X, f X ≠ 0 → ∀ i j, X i j ∈ 𝒪[k]) : HasCompactSupport f := by
  haveI := GlobalTheory.SplitWeil.t2Space k
  have hK := isCompact_univ_pi fun _ : Fin m => isCompact_univ_pi fun _ : Fin n => GlobalTheory.SplitWeil.isCompact_int k
  refine HasCompactSupport.intro (f := f) hK fun X hX => ?_
  by_contra h
  exact hX (Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => hf X h i j)
end GlobalTheory.StdPairCone
