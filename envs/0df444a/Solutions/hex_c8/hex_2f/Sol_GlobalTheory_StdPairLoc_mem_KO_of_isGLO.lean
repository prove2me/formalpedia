-- Prove2me | solution 1 for GlobalTheory.StdPairLoc.mem_KO_of_isGLO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:03.252216+00:00
-- url     : https://prove2.me/submissions/985d5eb3-82ef-4264-9ede-3f1c61ad0fca

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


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
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.StdPairLoc
theorem _root_.solution {n : ℕ} (g : GL (Fin n) k) (hg : IsGLO g.val) : g ∈ KO k (Fin n) := by
  let M₀ : Matrix (Fin n) (Fin n) 𝒪[k] := fun i j => ⟨g.val i j, hg.1 i j⟩
  have hM : (algebraMap 𝒪[k] k).mapMatrix M₀ = g.val := by ext i j; rfl
  have hv : valuation k (algebraMap 𝒪[k] k M₀.det) = 1 := by rw [RingHom.map_det, hM]; exact hg.2
  have hdet : IsUnit M₀.det :=
    (Valuation.integer.integers (valuation k)).isUnit_of_one
      (isUnit_iff_ne_zero.2 (by rw [RingHom.map_det, hM]; exact g.det_ne_zero)) hv
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M₀).2 hdet
  exact ⟨u, Units.ext (by rw [← hM, ← hu]; rfl)⟩
end GlobalTheory.StdPairLoc
