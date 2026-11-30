-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:38.65077+00:00
-- url     : https://prove2.me/submissions/247661c6-8ec4-46c7-a4d5-c6c9e81f012a

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_e5.hex_5c.Thm_UpperTheory_V_Hi_GlAx_mem_low
import Theorems.hex_e8.hex_d9.Thm_UpperTheory_V_Hi_GlAx_udl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution (c : ℕ) {y x : GL (Fin n) k} (hy : y ∈ (glData k n).Nm c) (hx : x ∈ (glData k n).N) :
    ∃ x' ∈ (glData k n).N, ∃ t ∈ (glData k n).Tc c, ∃ y' ∈ (glData k n).Nm c, y * x = x' * t * y' := by
  obtain ⟨-, y₀, hy₀, rfl⟩ := hy
  obtain ⟨hx, x₀, rfl⟩ := hx
  obtain ⟨u, hu, t, l, hl, ht1, hl1, e⟩ := udl (IsLocalRing.maximalIdeal 𝒪[k] ^ (c + 1))
    (Ideal.pow_le_self (Nat.succ_ne_zero c)) (x₀⁻¹ * y₀ * x₀)
    (by rw [map_mul, map_mul, MonoidHom.mem_ker.1 hy₀, map_inv, mul_one, inv_mul_cancel])
  rw [mem_unipB] at hu
  rw [mem_low] at hl
  refine ⟨GeneralLinearGroup.map (algebraMap 𝒪[k] k) (x₀ * u), ⟨?_, _, rfl⟩,
    GeneralLinearGroup.map (algebraMap 𝒪[k] k) (diagT _ (Fin n) t),
    ⟨⟨fun i => Units.map (algebraMap 𝒪[k] k).toMonoidHom (t i), fun i => ?_, ?_⟩, _, ht1, rfl⟩,
    GeneralLinearGroup.map (algebraMap 𝒪[k] k) l, ⟨mem_low.2 ⟨fun i j h => ?_, fun i => ?_⟩, _, hl1, rfl⟩, ?_⟩
  · rw [map_mul]
    exact mul_mem hx ((mem_unipB _).2 ⟨fun i j h => congrArg (algebraMap 𝒪[k] k) (hu.1 i j h),
      fun i => congrArg (algebraMap 𝒪[k] k) (hu.2 i)⟩)
  · exact (Valuation.integer.integers (valuation k)).one_of_isUnit (t i).isUnit
  · refine Units.ext ?_
    change _ = (diagT _ (Fin n) t).val.map (algebraMap 𝒪[k] k)
    rw [val_diagT, val_diagT, diagonal_map (map_zero _)]
    rfl
  · exact congrArg (algebraMap 𝒪[k] k) (hl.1 i j h)
  · exact congrArg (algebraMap 𝒪[k] k) (hl.2 i)
  · rw [← map_mul, ← map_mul, ← map_mul, mul_assoc x₀, mul_assoc x₀, ← e]
    congr 1
    group
end UpperTheory.V.Hi.GlAx
