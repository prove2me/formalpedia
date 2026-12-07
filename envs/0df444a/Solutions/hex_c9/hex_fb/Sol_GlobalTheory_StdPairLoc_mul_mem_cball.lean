-- Prove2me | solution 1 for GlobalTheory.StdPairLoc.mul_mem_cball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:05.531614+00:00
-- url     : https://prove2.me/submissions/6923f25f-2766-4361-b18a-951815ec8aaa

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
theorem _root_.solution {m n p : ℕ} (s : kˣ) (κ : Matrix (Fin m) (Fin n) k) (hκ : ∀ i j, κ i j ∈ 𝒪[k])
    (N : Matrix (Fin n) (Fin p) k) (hN : ∀ i j, N i j ∈ cball s) : ∀ i j, (κ * N) i j ∈ cball s := by
  intro i j
  show valuation k ((κ * N) i j) ≤ valuation k (s : k)
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  have h1 : valuation k (κ i l) ≤ 1 := (Valuation.mem_integer_iff _ _).1 (hκ i l)
  have h2 : valuation k (N l j) ≤ valuation k (s : k) := hN l j
  calc valuation k (κ i l) * valuation k (N l j) ≤ 1 * valuation k (s : k) := mul_le_mul' h1 h2
    _ = _ := one_mul _
end GlobalTheory.StdPairLoc
